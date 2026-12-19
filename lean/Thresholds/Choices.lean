import Thresholds.ProbTools

/-! Drawing independent uniform coordinates, taking unions and choosing a good outcome. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo

open Thresholds.Clean
variable {α β ι : Type*}

theorem prob_fst [Finite β] [Nonempty β] (S : Set α) :
    prob ((Prod.fst : α × β → α) ⁻¹' S) = prob S := by
  rw [← Set.prod_univ, prob, Set.ncard_prod, Set.ncard_univ, Nat.card_prod,
    Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

theorem prob_snd [Finite α] [Nonempty α] (S : Set β) :
    prob ((Prod.snd : α × β → β) ⁻¹' S) = prob S := by
  rw [← Set.univ_prod, prob, Set.ncard_prod, Set.ncard_univ, Nat.card_prod,
    Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

theorem prob_many [Finite α] [Nonempty α] [Finite ι]
    (S : Set α) (T : ι → Set α) {r : ℝ} (hc : ∀ x ∈ S, ∃ i, x ∈ T i)
    (he : ∀ i, prob (T i) ≤ r) : prob S ≤ (Nat.card ι : ℝ) * r := by
  let _ := Fintype.ofFinite ι
  refine (prob_cover S T hc).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]

theorem exists_outside [Finite α] [Nonempty α] {S : Set α} (h : prob S < 1) : ∃ x, x ∉ S := by
  by_contra! h'
  rw [Set.eq_univ_of_forall h', prob, Set.ncard_univ,
    div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at h
  exact h.false

end Thresholds.Geo

