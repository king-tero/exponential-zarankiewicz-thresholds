import Thresholds.AppEstimate

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi
open Filter

theorem shifted_factorial (v k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1-ε) * (n : ℝ)^v ≤ ((n-k).descFactorial v : ℝ) := by
  have h := ((tendsto_natCast_atTop_atTop.const_div_atTop ((k+v : ℕ) : ℝ)).const_sub 1).pow v
  rw [sub_zero, one_pow] at h
  filter_upwards [h.eventually_const_lt (show 1-ε < 1 by linarith),
    eventually_gt_atTop (k+v)] with n hn hkv
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine (mul_le_mul_of_nonneg_right hn.le (pow_nonneg hn₀.le v)).trans ?_
  rw [← mul_pow, sub_mul, one_mul, div_mul_cancel₀ _ hn₀.ne', ← Nat.cast_sub hkv.le,
    ← Nat.cast_pow, Nat.cast_le]
  exact (Nat.pow_le_pow_left (by omega : n-(k+v) ≤ n-k+1-v) v).trans
    (Nat.pow_sub_le_descFactorial (n-k) v)

end Thresholds.Multi
