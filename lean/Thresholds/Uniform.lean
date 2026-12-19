import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds

open Finset

private def potential (x : ℝ) : ℝ := 35 + 22 * x + 24 / 5 * x ^ 2 + 9 / 25 * x ^ 3

private lemma potential_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ potential x := by
  unfold potential
  positivity

private lemma potential_step {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 61 / 200) :
    (4 + x)^3 / 4 + y * potential (x + 1) ≤ potential x := by
  have h : 5000 * (potential x - 61 / 200 * potential (x + 1) - (4 + x)^3 / 4) =
      x^3 + 33 * x^2 + 163 * x + 206 := by unfold potential; ring
  have hnonneg : 0 ≤ x^3 + 33 * x^2 + 163 * x + 206 := by positivity
  linarith only [h, hnonneg, mul_le_mul_of_nonneg_right hy
    (potential_nonneg (show 0 ≤ x + 1 by positivity))]

/-- Every finite truncation has the same bound. No interchange of limits is used. -/
theorem shifted_sum_le {y : ℝ} (hy : 0 ≤ y) (hmax : y ≤ 61 / 200) (N : ℕ) :
    ∑ j ∈ range N, (4 + (j : ℝ))^3 / 4 * y^j ≤ 35 := by
  have haux (n : ℕ) :
      (∑ j ∈ range n, (4 + (j : ℝ))^3 / 4 * y^j) + y^n * potential n ≤ 35 := by
    induction n with
    | zero => norm_num [potential]
    | succ n ih =>
      rw [sum_range_succ, pow_succ y n, Nat.cast_succ]
      linarith only [ih, mul_le_mul_of_nonneg_left
        (potential_step (Nat.cast_nonneg n) hmax) (pow_nonneg hy n)]
  exact (le_add_of_nonneg_right
    (mul_nonneg (pow_nonneg hy N) (potential_nonneg (Nat.cast_nonneg N)))).trans (haux N)

lemma ratio_le {q S : ℝ} (hq : 67 ≤ q) (hS : 32 ≤ S) :
    q ^ (-Real.sqrt S / 20) ≤ (61 / 200 : ℝ) := by
  have hsqrt : (20 * 13 / 46 : ℝ) ≤ Real.sqrt S :=
    Real.le_sqrt_of_sq_le (by linarith)
  apply le_of_pow_le_pow_left₀ (n := 46) (by decide) (by norm_num)
  rw [← Real.rpow_mul_natCast (show 0 ≤ q by linarith)]
  calc
    _ ≤ q ^ (-(13 : ℝ)) := Real.rpow_le_rpow_of_exponent_le
      (by linarith) (by norm_num; linarith)
    _ ≤ (67 : ℝ) ^ (-(13 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hq (by norm_num)
    _ ≤ (61 / 200 : ℝ) ^ 46 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 67)]
      norm_num

/-- The total over all lengths in Lemma 10, also valid for any cutoff N. -/
theorem uniform_length_bound {q S : ℝ} (hq : 67 ≤ q) (hS : 32 ≤ S) (N : ℕ) :
    (∑ l ∈ Icc 4 N, (l : ℝ)^3 / 4 * q ^ (-((l : ℝ) * Real.sqrt S) / 20))
      ≤ 35 * q ^ (-Real.sqrt S / 5) := by
  have hq0 : 0 < q := by linarith
  have hr : Icc 4 N = Ico 4 (N + 1) := by
    ext i
    simp
  rw [hr, sum_Ico_eq_sum_range]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (shifted_sum_le (Real.rpow_nonneg hq0.le _) (ratio_le hq hS) (N + 1 - 4))
    (Real.rpow_nonneg hq0.le _))
  rw [sum_mul]
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  rw [mul_assoc, ← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0]
  push_cast
  congr 2
  ring

theorem uniform_length_decay {q S : ℕ} (hp : IsPrimePow q) (hlarge : 2 * S < q)
    (hS : 32 ≤ S) :
    (∑ l ∈ Icc 4 S, (l : ℝ)^3 / 4 * (q : ℝ) ^ (-((l : ℝ) * Real.sqrt S) / 20))
      ≤ 35 * (q : ℝ) ^ (-(113 / 100 : ℝ)) := by
  have hq : 67 ≤ q := by
    by_contra! hh
    have hl : 65 ≤ q := by omega
    interval_cases q
    · exact (by decide +kernel : ¬ IsPrimePow (65 : ℕ)) hp
    · exact (by decide +kernel : ¬ IsPrimePow (66 : ℕ)) hp
  have hs : (32 : ℝ) ≤ S := by exact_mod_cast hS
  refine (uniform_length_bound (by exact_mod_cast hq) hs S).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q))
  have : (113 / 20 : ℝ) ≤ Real.sqrt S := Real.le_sqrt_of_sq_le (by linarith)
  linarith

end Thresholds
end
