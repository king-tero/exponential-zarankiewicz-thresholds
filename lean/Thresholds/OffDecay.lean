import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Each block of 4q shrinking steps reduces the container size by at least half. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Off

theorem shrink {q j s M f : ℕ} (hq : 0 < q) (hM : M ≤ (2^j)^(64*s)) (hf : f = 256*s*j*q) :
    (M : ℝ) * (1 - 1 / (4 * (q : ℝ))) ^ f ≤ 1 := by
  let x := 1 / (4 * (q : ℝ))
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ 1-x := by
    have h : (1 : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast (show 1 ≤ 4*q by omega)
    exact sub_nonneg.mpr (by simpa [x] using one_div_le_one_div_of_le zero_lt_one h)
  have htwo : 2 ≤ (1+x)^(4*q) := by
    have h := one_add_mul_le_pow (show -2 ≤ x by linarith) (4*q)
    have he : ((4*q : ℕ) : ℝ)*x = 1 := by unfold x; push_cast; field_simp
    rwa [he, one_add_one_eq_two] at h
  have hblock : 2 * (1-x)^(4*q) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right htwo (pow_nonneg hy _)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) hy) (by nlinarith [sq_nonneg x])
  have hm : (M : ℝ) ≤ (2 : ℝ)^(j*(64*s)) := by rw [pow_mul]; exact_mod_cast hM
  refine (mul_le_mul_of_nonneg_right hm (pow_nonneg hy f)).trans ?_
  rw [show f = 4*q*(j*(64*s)) by rw [hf]; ring, pow_mul (1-x), ← mul_pow]
  exact pow_le_one₀ (by positivity) hblock

end Thresholds.Off
