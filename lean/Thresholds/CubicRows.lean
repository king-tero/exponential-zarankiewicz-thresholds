import Thresholds.FlexDefs

/-! Limits of the additional row counts at cubic growth of the target. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Filter Real Topology

private theorem rounded_limit (f : ℕ → ℝ) {b : ℝ} (hf : ∀ S, 0 ≤ f S)
    (h : Tendsto (fun S => f S / S) atTop (𝓝 b)) :
    Tendsto (fun S : ℕ => (⌈f S⌉₊ : ℝ) / S) atTop (𝓝 b) := by
  have hu := h.add (tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ))
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h hu ?_ ?_
  · exact fun S => div_le_div_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg S)
  · intro S
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (hf S)).le (Nat.cast_nonneg S)

variable {T : ℕ → ℕ} {c : ℝ}

theorem u_limit (h : Tendsto (fun S => (T S : ℝ)/(S : ℝ)^3) atTop (𝓝 c)) :
    Tendsto (fun S : ℕ => (scaleU S (T S) : ℝ)/S) atTop (𝓝 (√(6*c))) := by
  refine rounded_limit (fun S => √(6*(T S : ℝ)/S)) (fun _ => sqrt_nonneg _) ?_
  refine (h.const_mul 6).sqrt.congr fun S => ?_
  rw [← mul_div_assoc, show (S : ℝ)^3 = S*(S : ℝ)^2 by ring, ← div_div,
    sqrt_div (by positivity), sqrt_sq (Nat.cast_nonneg S)]

theorem v_limit (h : Tendsto (fun S => (T S : ℝ)/(S : ℝ)^3) atTop (𝓝 c)) :
    Tendsto (fun S : ℕ => (scaleV (T S) : ℝ)/S) atTop (𝓝 0) := by
  refine rounded_limit (fun S => √(√(24*(T S : ℝ)))) (fun _ => sqrt_nonneg _) ?_
  have hv := ((h.const_mul 24).div_atTop tendsto_natCast_atTop_atTop).sqrt.sqrt
  rw [sqrt_zero, sqrt_zero] at hv
  refine hv.congr fun S => ?_
  rw [← mul_div_assoc, div_div, show (S : ℝ)^3*S = ((S : ℝ)^2)^2 by ring,
    sqrt_div (by positivity), sqrt_sq (sq_nonneg _), sqrt_div (by positivity),
    sqrt_sq (Nat.cast_nonneg S)]

theorem flex_rows_limit (h : Tendsto (fun S => (T S : ℝ)/(S : ℝ)^3) atTop (𝓝 c)) :
    Tendsto (fun S : ℕ => (flexRows S (T S) : ℝ)/S) atTop (𝓝 (2*√(6*c))) := by
  have hr := ((u_limit h).const_mul 2).add (v_limit h)
  rw [add_zero] at hr
  simpa only [flexRows, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc] using hr

end Thresholds.App
