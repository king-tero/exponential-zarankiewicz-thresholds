import Thresholds.WindowLow
import Thresholds.WindowPartition

/-! Separating tuples in a column set from those that meet its complement. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window
open scoped Classical

variable {X Y : Type*}

theorem split_count [Fintype X] [Fintype Y] {b : ℕ}
    (hb : 1 ≤ b) (A : X → Y → Prop) (V : Set Y) (a : ℕ) :
    count A b a = count (part A V) b a + ∑ g : Fin a ↪ Y, (low A V g).descFactorial b := by
  rw [count_columns, count_part, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hz : (0 : ℕ).descFactorial b = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hb
  by_cases hg : ∀ i, g i ∈ V
  · rw [low, ite_eq_left hg, ite_eq_left hg, hz, add_zero]
  · rw [low, ite_eq_right hg, ite_eq_right hg, zero_add]

theorem pure_sum [Fintype X] [Fintype Y] {b : ℕ}
    (hb : 1 ≤ b) (A : X → Y → Prop) (V : Set Y) (a s : ℕ) :
    ∑ g : Fin a ↪ Y, (pure A V s g).descFactorial b ≤ (s-1).descFactorial b * Vᶜ.ncard^a := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow Vᶜ.ncard a))
  rw [← tuple_card, Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  by_cases hg : ∀ i, g i ∈ Vᶜ
  · rw [pure, ite_eq_left hg, ite_eq_left hg, mul_one]
    exact Nat.descFactorial_le b (min_le_right _ _)
  · rw [pure, ite_eq_right hg, ite_eq_right hg, mul_zero, Nat.descFactorial_eq_zero_iff_lt.mpr hb]

theorem low_sum [Fintype X] [Fintype Y] {s t : ℕ} {A : X → Y → Prop}
    (h : sparse A s t) (V : Set Y) (a : ℕ) :
    ∑ g : Fin a ↪ Y, (low A V g).descFactorial s ≤ (Fintype.card X)^s * t^a := by
  refine le_trans ?_ (count_sparse h a)
  rw [count_columns]
  refine Finset.sum_le_sum fun g _ => Nat.descFactorial_le s ?_
  unfold low
  split
  · exact Nat.zero_le _
  · exact le_rfl

end Thresholds.Window
