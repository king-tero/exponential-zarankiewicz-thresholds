import Thresholds.OffDefs
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.Order.Chebyshev

/-! Trace bounds for the sum of a symmetric matrix on a square block. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Off

variable {X : Type*} [Fintype X]

private theorem sq_sum_le_full (U : Finset X) (f : X → ℝ) :
    (∑ x ∈ U, f x) ^ 2 ≤ (U.card : ℝ) * ∑ x, (f x) ^ 2 := by
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

variable [DecidableEq X] {A : Matrix X X ℝ}

private theorem trace_sq (hA : A.IsSymm) :
    Matrix.trace (A ^ 2) = ∑ x, ∑ y, (A x y) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, pow_two, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hA.apply x y]

theorem trace_nonneg (hA : A.IsSymm) : 0 ≤ Matrix.trace (A ^ 16) := by
  rw [show 16 = 8 * 2 by rfl, pow_mul, trace_sq (hA.pow 8)]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private noncomputable def block (A : Matrix X X ℝ) (U : Finset X) :=
  ∑ x ∈ U, ∑ y ∈ U, A x y

private theorem block_sq (hA : A.IsSymm) (U : Finset X) :
    block (A ^ 2) U = ∑ x, (∑ y ∈ U, A x y) ^ 2 := by
  simp only [block, pow_two, Matrix.mul_apply]
  calc
    _ = ∑ x ∈ U, ∑ z, ∑ y ∈ U, A x z * A z y :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, hA.apply z x]

private theorem sq_block_le (hA : A.IsSymm) (U : Finset X) :
    (block A U) ^ 2 ≤ (U.card : ℝ) * block (A ^ 2) U := by
  rw [block_sq hA U]
  exact sq_sum_le_full U fun x => ∑ y ∈ U, A x y

private theorem block_sq_le_trace (hA : A.IsSymm) (U : Finset X) :
    block (A ^ 2) U ≤ (U.card : ℝ) * Matrix.trace (A ^ 2) := by
  rw [block_sq hA U, trace_sq hA, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => sq_sum_le_full U (A x)

private theorem trace_block_bound (hA : A.IsSymm) (U : Finset X) (k : ℕ) :
    (block A U) ^ (2 ^ (k+1)) ≤ (U.card : ℝ) ^ (2 ^ (k+1)) * Matrix.trace (A ^ (2 ^ (k+1))) := by
  induction k generalizing A with
  | zero =>
    rw [pow_one, pow_two (U.card : ℝ), mul_assoc]
    exact (sq_block_le hA U).trans
      (mul_le_mul_of_nonneg_left (block_sq_le_trace hA U) (Nat.cast_nonneg _))
  | succ k ih =>
    rw [pow_succ' (2 : ℕ) (k+1), pow_mul (block A U), pow_mul A]
    refine (pow_le_pow_left₀ (sq_nonneg _) (sq_block_le hA U) (2 ^ (k+1))).trans ?_
    rw [mul_pow, two_mul, pow_add (U.card : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (hA.pow 2)) (by positivity)

theorem trace_test (hA : A.IsSymm) (U : Finset X) :
    (∑ x ∈ U, ∑ y ∈ U, A x y) ^ 16 ≤ (U.card : ℝ) ^ 16 * Matrix.trace (A ^ 16) :=
  trace_block_bound hA U 3

end Thresholds.Off
