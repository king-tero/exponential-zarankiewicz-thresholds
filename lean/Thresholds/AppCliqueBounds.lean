import Thresholds.AppCounting
import Thresholds.AppClique
import Thresholds.AppMoment
import Thresholds.AppPowers
import Thresholds.AppNeighbour

/-! Matching powers for clique counts. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Filter Real

variable {m s t n : ℕ}

private theorem pair_upper (hs : 1 ≤ s) (t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj],
      (completeBipartiteGraph (Fin s) (Fin t)).Free G →
      ((G.cliqueSet 2).ncard:ℝ) ≤ C * (Fintype.card X:ℝ)^(cliqueExponent 2 s) := by
  obtain ⟨C,hC,h⟩ := degree_power hs t
  refine ⟨1+C,by positivity,?_⟩
  intro X _ _ G _ hf
  have hdeg := h G hf
  have hsum := lower_moment hs (by norm_num : (0:ℝ) ≤ 1) (by exact_mod_cast hs)
    hC (fun x => G.degree x) hdeg
  have he : cliqueExponent 2 s = 1 + 1*(1-1/(s:ℝ)) := by
    unfold cliqueExponent
    norm_num
    ring
  rw [he, clique_two]
  refine le_trans ?_ hsum
  simp only [rpow_one, ← Nat.cast_sum]
  rw [G.sum_degrees_eq_twice_card_edges, ← SimpleGraph.card_edgeSet, Set.fintypeCard_eq_ncard]
  exact_mod_cast (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))

theorem clique_upper (hs : 1 ≤ s) (hm : 2 ≤ m) (hms : m ≤ s+1) (t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj],
      (completeBipartiteGraph (Fin s) (Fin t)).Free G →
      ((G.cliqueSet m).ncard:ℝ) ≤ C * (Fintype.card X:ℝ)^(cliqueExponent m s) := by
  induction m,hm using Nat.le_induction generalizing s with
  | base => exact pair_upper hs t
  | succ m hm ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have hs' : 1 ≤ s := by omega
    obtain ⟨A,hA,h⟩ := ih hs' (by omega)
    obtain ⟨C,hC,hc⟩ := degree_power hs t
    obtain ⟨ha,ha',he⟩ := exponent_step hs' hm (by omega)
    refine ⟨A*(1+C),by positivity,?_⟩
    intro X _ _ G _ hG
    have hdeg := hc G hG
    have hsum := lower_moment hs ha (by simpa using ha') hC (fun x => G.degree x) hdeg
    rw [he] at hsum
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hsum hA.le)
    rw [Finset.mul_sum]
    refine (Nat.cast_le (α := ℝ) |>.mpr (clique_neighbours G m)).trans ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simpa only [SimpleGraph.card_neighborSet_eq_degree] using
      h _ (neighbourhood_free hG x)


theorem clique_lower (hs : 2 ≤ s) (ht : ordinaryWidth s < t) (m : ℕ)
    (he : m.choose 2 ≤ edgeBudget 2 s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (completeBipartiteGraph (Fin s) (Fin t)).Free G ∧
      (1/(m.factorial:ℝ)-ε)*(n:ℝ)^(cliqueExponent m s) ≤ ((G.cliqueSet m).ncard:ℝ) := by
  rw [← Colour.level_two hs] at ht
  have h := counting_lower (by decide : 2 ≤ 2) hs ht (pairs m) (pairs_uniform m)
    (by rwa [pairs_card]) hε
  filter_upwards [h] with n hn
  obtain ⟨F,_,hf,hc⟩ := hn
  rw [pairs_automorphisms, pairs_card, graph_cliques] at hc
  exact ⟨graph F,graph_free hf,hc⟩

/-- For each fixed parameter tuple in the stated range the lower and upper
bounds have exactly the same exponent, with a nonzero lower constant. -/
theorem clique_order (hs : 2 ≤ s) (hm : 2 ≤ m) (hms : m ≤ s+1)
    (ht : ordinaryWidth s < t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∃ G : SimpleGraph (Fin n), (completeBipartiteGraph (Fin s) (Fin t)).Free G ∧
        c*(n:ℝ)^(cliqueExponent m s) ≤ ((G.cliqueSet m).ncard:ℝ)) ∧
      ∀ G : SimpleGraph (Fin n), (completeBipartiteGraph (Fin s) (Fin t)).Free G →
        ((G.cliqueSet m).ncard:ℝ) ≤ C*(n:ℝ)^(cliqueExponent m s) := by
  classical
  have he : m.choose 2 ≤ edgeBudget 2 s :=
    (Nat.choose_le_pow m 2).trans ((show m^2 ≤ 4*s^2 by nlinarith).trans
      (budget_lower (by decide : 2 ≤ 2) hs))
  obtain ⟨C,hC,h⟩ := clique_upper (by omega : 1 ≤ s) hm hms t
  have hf : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hpos : 0 < 1/(m.factorial:ℝ) := by positivity
  refine ⟨1/(m.factorial:ℝ) - 1/(m.factorial:ℝ)/2,C,by linarith,hC,?_⟩
  filter_upwards [clique_lower hs ht m he (half_pos hpos)] with n hn
  exact ⟨hn,fun G hG => by simpa only [Fintype.card_fin] using h G hG⟩

end Thresholds.App

