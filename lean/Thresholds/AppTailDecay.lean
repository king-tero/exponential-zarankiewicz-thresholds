import Thresholds.AppExtremal

/-! Converting a geometric tail bound to an arbitrary inverse power. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App

open Real

theorem tail_decay {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) (D E : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {m n t : ℕ} {p : ℝ}, 0 < n → m ≤ n → 0 ≤ p →
      (n : ℝ) * p ≤ (1-δ) * t → A * log n ≤ t →
      (1 + δ*p)^m / (1+δ)^t ≤ (n : ℝ)^(-((D+E : ℕ) : ℝ)) := by
  have hrate : 0 < log (1+δ) - δ*(1-δ) := by
    apply sub_pos.mpr
    calc
      δ * (1-δ) < δ / (1+δ) := by
        have ha := mul_pos hd (sub_pos.mpr hu)
        rw [lt_div_comm₀ ha (by positivity), lt_div_iff₀ ha]
        linarith only [show 0 < δ^3 by positivity]
      _ = 1 - (1+δ)⁻¹ := by field_simp; ring
      _ ≤ log (1+δ) := one_sub_inv_le_log_of_pos (by positivity)
  refine ⟨(((D+E : ℕ) : ℝ) + 1) / (log (1+δ) - δ*(1-δ)), by positivity, ?_⟩
  intro m n t p hn hm hp hnp ht
  have hlog : 0 ≤ log (n : ℝ) := log_nonneg (Nat.one_le_cast.mpr hn)
  rw [div_mul_eq_mul_div, div_le_iff₀' hrate] at ht
  have hmp := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hp).trans hnp
  have hb : log (1 + δ*p) ≤ δ*p := by
    simpa using log_le_sub_one_of_pos (show 0 < 1 + δ*p by positivity)
  rw [← log_le_log_iff (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_pow, log_rpow (by positivity)]
  linarith only [ht, hlog, mul_le_mul_of_nonneg_left hmp hd.le,
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m)]

end Thresholds.App
