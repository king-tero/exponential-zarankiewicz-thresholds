import Thresholds.LocalBarrier
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.MvPolynomial.Basic

set_option autoImplicit false
set_option warningAsError true

open MvPolynomial
noncomputable section
namespace Thresholds.Examples

variable {K : Type*} [Field K] {N s : ℕ}

/-- The elementary symmetric equation of degree k+1. -/
def aux (k : Fin (N - s)) : MvPolynomial (Fin N) K :=
  ∑ U ∈ (Finset.univ : Finset (Fin N)).powersetCard (k.val + 1), ∏ i ∈ U, X i

theorem at_origin (k : Fin (N - s)) :
    eval (0 : Fin N → K) (aux (s := s) k) = 0 := by
  rw [aux, map_sum]
  apply Finset.sum_eq_zero
  intro U hU
  have hu := (Finset.mem_powersetCard.mp hU).2
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  rw [map_prod]
  exact Finset.prod_eq_zero hi (by simp)

theorem unit_bound {g : MvPolynomial (Fin N) K} {d : ℕ} (hg : g.totalDegree ≤ d) :
    weightBound (fun _ => 1) g (d : ℝ) := by
  intro m hm
  have h := (MvPolynomial.le_totalDegree hm).trans hg
  rw [Finsupp.sum_fintype _ _ (by simp)] at h
  simp only [mul_one]
  exact_mod_cast h

theorem aux_degree (k : Fin (N - s)) :
    (aux (s := s) (K := K) k).totalDegree ≤ k.val + 1 := by
  apply totalDegree_finsetSum_le
  intro U hU
  apply (totalDegree_finsetProd U (fun i => (X i : MvPolynomial (Fin N) K))).trans
  simp [(Finset.mem_powersetCard.mp hU).2]

theorem selected_isolates (T : Finset (Fin N)) (hT : T.card = s) :
    isolatesGeometrically (0 : Fin N → K)
      (selectedFamily (aux (s := s)) (fun i => X i) T) := by
  classical
  refine ⟨1, by simp, ?_⟩
  intro x hx _
  let U := Finset.univ.filter (fun i => x i ≠ 0)
  have hsub : U ⊆ Tᶜ := by
    intro i hi
    apply Finset.mem_compl.mpr
    intro hit
    have hz := hx (.inr ⟨i, hit⟩)
    have hxi : x i = 0 := by simpa [selectedFamily] using hz
    exact (Finset.mem_filter.mp hi).2 hxi
  have hub := Finset.card_le_card hsub
  rw [Finset.card_compl, Fintype.card_fin, hT] at hub
  funext i
  simp only [Function.comp_apply, Pi.zero_apply, map_zero]
  by_contra hi
  have hpos := Finset.card_pos.mpr (show U.Nonempty from ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hi⟩⟩)
  let k : Fin (N - s) := ⟨U.card - 1, by omega⟩
  have hk : U.card = k.val + 1 := by dsimp [k]; omega
  have hz := hx (.inl k)
  simp only [selectedFamily, Sum.elim_inl, aux, map_sum, map_prod, map_X, eval_X] at hz
  have hUm : U ∈ (Finset.univ : Finset (Fin N)).powersetCard (k.val + 1) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hk⟩
  rw [Finset.sum_eq_single_of_mem U hUm] at hz
  · exact (Finset.prod_ne_zero_iff.mpr (fun j hj => (Finset.mem_filter.mp hj).2)) hz
  · intro V hV hne
    have hcard := (Finset.mem_powersetCard.mp hV).2
    have hn : ¬V ⊆ U := fun h => hne (Finset.eq_of_subset_of_card_le h (by omega))
    obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp hn
    apply Finset.prod_eq_zero hj
    exact not_ne_iff.mp (fun h => hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

theorem example_family (K : Type*) [Field K] [Fintype K] {s N : ℕ}
    (hs : 4 ≤ s) (hsN : s ≤ N) (hN : 2 * (s - 1) * Fintype.card K ^ (s - 2) < N) :
    (2 : ℝ) ^ (s - 1) ≤
      (∏ k : Fin (N - s), ((k.val + 1 : ℕ) : ℝ)) / ∏ _j : Fin N, (1 : ℝ) := by
  refine local_product_barrier (p := (0 : Fin N → K))
    (w := fun _ => 1) (d := fun k : Fin (N - s) => ((k.val + 1 : ℕ) : ℝ))
    (f := aux (s := s)) (z := fun i => X i)
    hs (by simp [Nat.sub_add_cancel hsN]) hN (by simp) (by intro i; positivity)
    (at_origin (s := s)) (by simp) (fun k => unit_bound (aux_degree (s := s) k)) ?_ ?_
  · intro i
    simpa using unit_bound (totalDegree_X (R := K) i).le
  · exact selected_isolates

theorem concrete :
    (2 : ℝ) ^ (4 - 1 : ℕ) ≤
      (∏ k : Fin (25 - 4), ((k.val + 1 : ℕ) : ℝ)) / ∏ _j : Fin 25, (1 : ℝ) :=
  example_family (ZMod 2) (s := 4) (N := 25) (by decide) (by decide)
    (by rw [ZMod.card]; norm_num)

end Thresholds.Examples
end
