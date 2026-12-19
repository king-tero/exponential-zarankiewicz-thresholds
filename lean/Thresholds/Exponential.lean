import Thresholds.Scale

/-! Absorbing the square-root error terms into a fixed larger exponential base. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds

open Real Filter

/-- A sufficient cutoff given by the gap between the binary logarithms of the bases. -/
theorem base_lt_of_sq {b c C : ℝ} {s : ℕ} (hc : 0 < c) (hb : c < b)
    (hs : (C / (logb 2 b - logb 2 c)) ^ 2 < (s : ℝ)) :
    c ^ s * (2 : ℝ) ^ (C * √(s : ℝ)) < b ^ s := by
  have h₂ : (1 : ℝ) < 2 := by norm_num
  have hgap := sub_pos.mpr (logb_lt_logb h₂ hc hb)
  have hroot := sqrt_pos_of_pos ((sq_nonneg _).trans_lt hs)
  have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ hgap).mp (lt_sqrt_of_sq_lt hs)) hroot
  rw [mul_right_comm (√(s : ℝ)), ← sq, sq_sqrt (Nat.cast_nonneg s)] at h
  apply (logb_lt_logb_iff h₂ (by positivity) (pow_pos (hc.trans hb) s)).mp
  rw [logb_mul (pow_pos hc s).ne' (by positivity), logb_pow,
    logb_rpow (by norm_num) (by norm_num), logb_pow, ← lt_sub_iff_add_lt', ← mul_sub]
  exact h

theorem eventual_base {b c : ℝ} (hc : 0 < c) (hb : c < b) (C : ℝ) :
    ∀ᶠ s : ℕ in Filter.atTop, c ^ s * (2 : ℝ) ^ (C * Real.sqrt (s : ℝ)) < b ^ s := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((C / (logb 2 b - logb 2 c)) ^ 2))] with s hs
  exact base_lt_of_sq hc hb hs

theorem eventual_4571 :
    ∀ᶠ s : ℕ in Filter.atTop, graphScaleBase ^ s * (2 : ℝ) ^ (84 * Real.sqrt (s : ℝ)) <
      (4571 / 1000 : ℝ) ^ s :=
  eventual_base (lt_trans (by norm_num) graphScaleBase_digits.1)
    (lt_trans graphScaleBase_digits.2 (by norm_num)) 84

theorem eventual_sided_base {b : ℝ} (hb : 2 < b) (a : ℝ) (ha : 1 ≤ a) :
    ∀ᶠ s : ℕ in Filter.atTop, (2 : ℝ) ^ ((s : ℝ) + 40 * Real.sqrt (a * s)) < b ^ s := by
  filter_upwards [eventual_base (by norm_num) hb (40 * √a)] with s hs
  rw [rpow_add (by norm_num), rpow_natCast, sqrt_mul (zero_le_one.trans ha), ← mul_assoc]
  exact hs

end Thresholds
