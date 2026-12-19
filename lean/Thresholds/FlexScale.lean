import Thresholds.FlexDefs
import Thresholds.ColourLevel

/-! Scale estimates with independent choices of terminal degree and number of lower cuts. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App

open Real

theorem flex_parameters {S T : ℕ} (hS : 2 ≤ S) (hT : 12*S^2 ≤ T) :
    3 * (flexRows S T : ℝ) ≤ 80 * √((T : ℝ)/(2*S)) ∧
    (flexRows S T : ℝ) + 2 + logb 2 (degreeProduct T (flexRows S T)) ≤
      80 * √((T : ℝ)/(2*S)) := by
  let a := (T : ℝ) / (2 * (S : ℝ)^2)
  have ht : 4 ≤ T := by nlinarith
  have hs : 0 < (S : ℝ) := by positivity
  have ha : 1 ≤ a := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * (S : ℝ)^2)).mpr
    rw [one_mul]
    exact_mod_cast (show 2*S^2 ≤ T by omega)
  have hceil : T = ⌈2 * a * (S : ℝ)^2⌉₊ := by
    rw [show 2 * a * (S : ℝ)^2 = T by unfold a; field_simp, Nat.ceil_natCast]
  have hu := sided_scale_parameters hS ha hceil
  rw [show a * S = (T : ℝ)/(2*S) by unfold a; field_simp] at hu
  have hlog := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ T by exact_mod_cast (by omega : 2 ≤ T))
  rw [logb_self_eq_one (by norm_num)] at hlog
  have hw : (flexRows S T : ℝ) = 2 * (scaleU S T : ℝ) + scaleV T := by
    unfold flexRows
    push_cast
    rfl
  have hv : scaleV T ≤ flexRows S T := Nat.le_add_left _ _
  have hv' := Nat.cast_nonneg (α := ℝ) (scaleV T)
  constructor <;> linarith only [hu, hw, hlog, hv', degree_log ht hv]

theorem flex_bound {S J T : ℕ} (hS : 2 ≤ S) (hJ : J ≤ S) (hT : 12*S^2 ≤ T) :
    (flexLevel S J T : ℝ) ≤ 4^(S-J) * graphScaleBase^J * 2^(80 * √((T : ℝ)/(2*S))) := by
  have hbase : 0 < graphScaleBase := by linarith [graphScaleBase_ge_four]
  have hprod : (0 : ℝ) < degreeProduct T (flexRows S T) := by
    apply Nat.cast_pos.mpr
    exact Finset.prod_pos fun i hi =>
      lt_of_lt_of_le (by decide : 0 < 4) (terminalDegree_spec T (Finset.mem_Icc.mp hi).1).1
  have hround := ordinary_rounding (S := J) (P := lowerCuts J) (R := cubicRows J)
    (b := 2*S + lowerCuts J + flexRows S T) (w := 2*(S-J) + flexRows S T) rfl rfl (by omega)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hround
  have h4 : logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, logb_pow, logb_self_eq_one (by norm_num)]
    norm_num
  unfold flexLevel
  dsimp only
  refine (Nat.floor_le (by positivity)).trans ?_
  apply (logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mp
  rw [logb_mul (by positivity) hprod.ne',
    logb_mul (by positivity : (4 : ℝ)^(S-J) * graphScaleBase^J ≠ 0) (by positivity),
    logb_mul (by positivity) (pow_pos hbase J).ne', logb_pow 2 4, h4,
    logb_pow 2 graphScaleBase, logb_rpow (by norm_num) (by norm_num)]
  linarith only [hround, (flex_parameters hS hT).2]

end Thresholds.App
