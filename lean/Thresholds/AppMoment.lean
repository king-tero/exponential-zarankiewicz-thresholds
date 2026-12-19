import Thresholds.KSTCount
import Thresholds.ColourGraph

/-! Degree moments for finite graphs avoiding a fixed complete bipartite graph. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App

private theorem degree_factorial {X : Type*} [Fintype X] {s t : ℕ}
    (G : SimpleGraph X) [DecidableRel G.Adj]
    (h : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    ∑ x, (G.degree x).descFactorial s ≤ (t-1) * (Fintype.card X)^s := by
  classical
  let e := (Fintype.equivFin X).symm
  let A := G.comap e
  let g := SimpleGraph.Iso.comap e G
  have hf : Sided.avoids A.Adj s t :=
    (Colour.free_iff A s t).mpr (SimpleGraph.Free.congr_right g h)
  have hd (i : Fin (Fintype.card X)) : Sided.colDegree A.Adj i = G.degree (e i) := by
    have he : {j | A.Adj j i} = A.neighborSet i := Set.ext fun j => A.adj_comm j i
    rw [Sided.colDegree, he, A.ncard_neighborSet]
    exact (g.degree_eq i).symm
  rw [← Equiv.sum_comp e (fun x => (G.degree x).descFactorial s)]
  simpa only [hd] using Sided.kst_count hf

theorem pow_le_descFactorial_bound (D s : ℕ) :
    D^s ≤ (2*s)^s + 2^s * D.descFactorial s := by
  rcases le_total D (2*s) with h | h
  · exact Nat.le_add_right_of_le (Nat.pow_le_pow_left h s)
  apply Nat.le_add_left_of_le
  calc
    D^s ≤ (2 * (D+1-s))^s := Nat.pow_le_pow_left (by omega) s
    _ = 2^s * (D+1-s)^s := Nat.mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial D s)

theorem degree_power {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type} [Fintype X] [DecidableEq X]
      (G : SimpleGraph X) [DecidableRel G.Adj],
      (completeBipartiteGraph (Fin s) (Fin t)).Free G →
      (∑ x : X, (G.degree x : ℝ)^s) ≤ C * (Fintype.card X : ℝ)^s := by
  let C := (2*s)^s + 2^s * (t-1)
  refine ⟨(C : ℝ), by unfold C; positivity, ?_⟩
  intro X _ _ G _ h
  have hb : ∑ x, G.degree x ^ s ≤ C * (Fintype.card X)^s := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
      pow_le_descFactorial_bound (G.degree x) s)).trans ?_
    unfold C
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
      ← Finset.mul_sum, add_mul, Nat.mul_comm (Fintype.card X), mul_assoc (2^s)]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : s ≠ 0) _))
      (Nat.mul_le_mul_left _ (degree_factorial G h))
  exact_mod_cast hb

end Thresholds.App
