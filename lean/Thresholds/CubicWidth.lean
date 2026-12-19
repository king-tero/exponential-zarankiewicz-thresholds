import Thresholds.FlexDefs

/-! The separate row and terminal contributions for a target growing cubically. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App

open Real Filter Topology

theorem fine_width {S T : ℕ} (hT : 4 ≤ T) :
    (flexLevel S S T : ℝ) ≤ graphScaleBase^S *
      2^(3*(flexRows S T : ℝ) + 3*scaleV T + 2 + 2*logb 2 T) := by
  have hbase : 0 < graphScaleBase := by linarith [graphScaleBase_ge_four]
  have hprod : (0 : ℝ) < degreeProduct T (flexRows S T) := by
    apply Nat.cast_pos.mpr
    exact Finset.prod_pos fun i hi =>
      lt_of_lt_of_le (by decide : 0 < 4) (terminalDegree_spec T (Finset.mem_Icc.mp hi).1).1
  have hround := ordinary_rounding (S := S) (P := lowerCuts S) (R := cubicRows S)
    (w := flexRows S T) rfl rfl rfl
  have hv : scaleV T ≤ flexRows S T := Nat.le_add_left _ _
  unfold flexLevel
  dsimp only
  refine (Nat.floor_le (by positivity)).trans ?_
  apply (logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mp
  rw [logb_mul (by positivity) hprod.ne', logb_mul (pow_pos hbase S).ne' (by positivity),
    logb_pow 2 graphScaleBase, logb_rpow (by norm_num) (by norm_num)]
  linarith only [hround, degree_log hT hv]

theorem cubic_log {T : ℕ → ℕ} {c : ℝ}
    (h : Tendsto (fun S => (T S : ℝ)/(S : ℝ)^3) atTop (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun S : ℕ => logb 2 (T S) / S) atTop (𝓝 0) := by
  have ha := (h.logb (b := 2) hc.ne').div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun S : ℕ => logb 2 S / S) atTop (𝓝 0) :=
    (isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hs := ha.add (hb.const_mul 3)
  rw [mul_zero, add_zero] at hs
  refine hs.congr' ?_
  filter_upwards [h.eventually_ne hc.ne'] with S hne
  obtain ⟨hT, hS⟩ := div_ne_zero_iff.mp hne
  rw [logb_div hT hS, logb_pow]
  push_cast
  ring

end Thresholds.App
