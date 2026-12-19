import Thresholds.FlexDefs

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Real Filter Topology

variable (d : ℕ) {E : ℕ → ℕ}

theorem adjusted_small (he : Tendsto (fun S => (E S : ℝ) / (S : ℝ)^3) atTop (𝓝 0)) :
    ∀ᶠ S : ℕ in atTop, adjusted d S (E S) = mainTarget d S + E S := by
  have h := he.const_mul 100
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const zero_lt_one, eventually_gt_atTop 0] with S hS hs
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (S : ℝ)^3), one_mul] at hS
  have hE : 100 * E S ≤ S^3 := by exact_mod_cast hS.le
  rw [adjusted, ite_eq_left hE]

theorem overhead_limit (he : Tendsto (fun S => (E S : ℝ) / (S : ℝ)^3) atTop (𝓝 0)) :
    Tendsto (fun S : ℕ => 80 * √((adjusted d S (E S) : ℝ) / (2*S)) / S) atTop (𝓝 0) := by
  have hr : Tendsto (fun S : ℕ => (adjusted d S (E S) : ℝ) / (S : ℝ)^3) atTop (𝓝 0) := by
    have h := (tendsto_natCast_atTop_atTop.const_div_atTop ((8*d - 4 : ℕ) : ℝ)).add he
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [adjusted_small d he, eventually_gt_atTop 0] with S hS hs
    simp only [hS, mainTarget, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    field_simp
  have h := (hr.div_const 2).sqrt.const_mul 80
  rw [zero_div, sqrt_zero, mul_zero] at h
  refine h.congr' (Eventually.of_forall fun S => ?_)
  dsimp only
  rw [div_div, show (S : ℝ)^3 * 2 = 2 * S * (S : ℝ)^2 by ring, ← div_div,
    sqrt_div' _ (sq_nonneg _), sqrt_sq (Nat.cast_nonneg _), mul_div_assoc]

theorem factor_limit (he : Tendsto (fun S => (E S : ℝ) / (S : ℝ)^3) atTop (𝓝 0)) :
    Tendsto (fun S : ℕ => graphScaleBase *
      (2 : ℝ)^(80 * √((adjusted d S (E S) : ℝ) / (2*S)) / S))
      atTop (𝓝 graphScaleBase) := by
  simpa only [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_zero, exp_zero, mul_one] using
    (((overhead_limit d he).const_mul (log 2)).rexp.const_mul graphScaleBase)

end Thresholds.App
