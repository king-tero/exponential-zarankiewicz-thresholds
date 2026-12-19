import Thresholds.WindowLow
import Thresholds.WindowPartition
import Thresholds.WindowSizes
import Thresholds.WindowHeavy

/-! The cost of large common rows for tuples meeting the high columns. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window

open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] {A : X → Y → Prop}
  {s n t a : ℕ} {w L : ℝ}

theorem large_cost (ha : 1 ≤ a) (hs : 2 ≤ s) (hn : 0 < n) (hL : 0 < L) (hw : 0 < w)
    (hX : Fintype.card X ≤ n) (hY : Fintype.card Y = n)
    (ht : (t : ℝ) ≤ n*w^s) (h : sparse A s t) :
    (cost A a (large A n w L) (high A n s w L) : ℝ) ≤
      2 * (s : ℝ) * L * a * (n*w*L^(s-1)) * (n : ℝ)^(a-1) := by
  have hhigh (x : X) : (cols (part A (high A n s w L)) x : ℝ) ≤ n*w*L^(s-1) :=
    cols_bound hs hn hL hw (Nat.cast_pos.mpr hn) hX ht (part_sparse h _)
      (fun y => y.property) x
  have hcols (x : X) : (cols A x : ℝ) ≤ n := by
    rw [cols, ← Set.fintypeCard_eq_ncard, ← hY, Nat.cast_le]
    exact Fintype.card_subtype_le _
  have ha' : 0 ≤ (a : ℝ) := zero_le_one.trans (Nat.one_le_cast.mpr ha)
  rw [cost, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ (large A n w L).toFinset,
          (a : ℝ) * (n*w*L^(s-1)) * (n : ℝ)^(a-1) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hhigh x) ha')
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hcols x) _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Set.toFinset_card, Set.fintypeCard_eq_ncard,
        mul_assoc (2 * (s : ℝ) * L * a), mul_assoc (2 * (s : ℝ) * L), mul_assoc (a : ℝ) (n*w*L^(s-1))]
      exact mul_le_mul_of_nonneg_right (large_card (by omega) hn hL hw hY ht h) (by positivity)

end Thresholds.Window
