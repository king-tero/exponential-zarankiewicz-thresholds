import Thresholds.CutTrace

/-! Uniform probabilities on finite spaces and their products. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo
open Thresholds.Clean

variable {α β γ : Type*}

theorem prob_nonneg (S : Set α) : 0 ≤ prob S :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem prob_union (S T : Set α) : prob (S ∪ T) ≤ prob S + prob T := by
  unfold prob
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_union_le S T)) (Nat.cast_nonneg _)

theorem prob_split {S T U : Set α} [Finite α] (h : S ⊆ T ∪ U) :
    prob S ≤ prob T + prob U := (prob_mono h).trans (prob_union T U)

theorem prob_equiv (e : α ≃ β) (S : Set β) :
    prob (e ⁻¹' S) = prob S := by
  unfold prob
  rw [Nat.card_congr e, ← Set.ncard_image_of_injective _ e.injective,
    Set.image_preimage_eq _ e.surjective]


theorem prob_product [Finite α] [Finite β] [Finite γ] [Nonempty α] [Nonempty β]
    (e : α × β ≃ γ) (S : Set γ) (B : Set β) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ b ∉ B, prob {a | e (a, b) ∈ S} ≤ r) : prob S ≤ prob B + r := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let _ := Fintype.ofFinite γ
  have hn : (0 : ℝ) < Nat.card β := by exact_mod_cast Nat.card_pos
  have h' (b : β) : prob {a | e (a, b) ∈ S} ≤ mark B b + r := by
    by_cases hb : b ∈ B
    · simp only [mark, ite_eq_left hb]
      exact (prob_le_one _).trans (le_add_of_nonneg_right hr)
    · simp only [mark, ite_eq_right hb, zero_add]
      exact h b hb
  rw [prob_slice e, div_le_iff₀ hn]
  apply (Finset.sum_le_sum (s := Finset.univ) fun b _ => h' b).trans
  rw [Finset.sum_add_distrib, sum_mark, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, prob, add_mul, div_mul_cancel₀ _ hn.ne', mul_comm r]

end Thresholds.Geo

