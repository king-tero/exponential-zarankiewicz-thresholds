import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt

/-! Binary logarithm estimates for the sided and graph thresholds in §§3 and 6. -/

namespace Thresholds
open Real

private theorem log₂_tangent {x : ℝ} (hx : 1 ≤ x) :
    logb 2 x ≤ 3 / 2 * (x - 1) := by
  have h : 2 / 3 ≤ log 2 := by linarith [log_two_gt_d9]
  apply (div_le_iff₀ (log_pos (show (1 : ℝ) < 2 by norm_num))).2
  have h' := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx)
  linarith only [log_le_sub_one_of_pos (zero_lt_one.trans_le hx), h']

private theorem log₂_pow_two (n : ℕ) : logb 2 ((2 : ℝ) ^ n) = n := by
  rw [logb_pow, logb_self_eq_one (by norm_num), mul_one]

/-- The last inequality of §3 holds already for x ≥ 1. -/
theorem sided_log_scale {x : ℝ} (hx : 1 ≤ x) :
    28 * x + 9 + 2 * logb 2 (9 / 4) + 8 * logb 2 x ≤ 40 * x := by
  have h := logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num)
    (show (0 : ℝ) < (9 / 4) ^ 2 by norm_num) (show (9 / 4 : ℝ) ^ 2 ≤ 2 ^ 3 by norm_num)
  rw [log₂_pow_two, logb_pow] at h
  norm_num at h
  linarith only [h, log₂_tangent hx]

/-- Apply the tangent bound at √S / 4 for the last inequality in §6. -/
theorem ordinary_log_scale {S : ℝ} (hS : 32 ≤ S) :
    76 * √S + 22 + 4 * logb 2 S ≤ 84 * √S := by
  have hs : 26 / 5 ≤ √S := le_sqrt_of_sq_le (by linarith)
  have hp : 0 < √S := by linarith
  have h := log₂_tangent (show 1 ≤ √S / 4 by linarith)
  have h4 := log₂_pow_two 2
  norm_num at h4
  rw [logb_div hp.ne' (by norm_num), h4] at h
  have hlog := logb_pow 2 (√S) 2
  rw [sq_sqrt (by linarith : 0 ≤ S)] at hlog
  norm_num at hlog
  linarith only [hs, h, hlog]

/-- The two ceiling parameters common to §§3 and 6. -/
noncomputable def scaleU (S T : ℕ) : ℕ := ⌈√(6 * (T : ℝ) / S)⌉₊
noncomputable def scaleV (T : ℕ) : ℕ := ⌈√(√(24 * (T : ℝ)))⌉₊

private theorem scaleU_le {S T : ℕ} {y : ℝ} (hy : 0 ≤ y)
    (h : 6 * (T : ℝ) / S ≤ y ^ 2) : (scaleU S T : ℝ) ≤ y + 1 := by
  exact (Nat.ceil_lt_add_one (sqrt_nonneg _)).le.trans
    (add_le_add_left (sqrt_le_iff.mpr ⟨hy, h⟩) 1)

private theorem scaleV_le {T : ℕ} {y : ℝ} (hy : 0 ≤ y)
    (h : 24 * (T : ℝ) ≤ y ^ 4) : (scaleV T : ℝ) ≤ y + 1 := by
  have hr : √(24 * (T : ℝ)) ≤ y ^ 2 := sqrt_le_iff.mpr ⟨sq_nonneg _, by linarith only [h]⟩
  exact (Nat.ceil_lt_add_one (sqrt_nonneg _)).le.trans
    (add_le_add_left (sqrt_le_iff.mpr ⟨hy, hr⟩) 1)

theorem scaleV_fourth (T : ℕ) : 24 * T ≤ scaleV T ^ 4 := by
  have hv : √(√(24 * (T : ℝ))) ≤ (scaleV T : ℝ) := Nat.le_ceil _
  rw [sqrt_le_iff, sqrt_le_iff] at hv
  have h : 24 * (T : ℝ) ≤ (scaleV T : ℝ) ^ 4 := by linarith only [hv.2.2]
  exact_mod_cast h

/-- §3, including the rounding in T, u and v. -/
theorem sided_scale_parameters {S T : ℕ} {a : ℝ} (hS : 2 ≤ S) (ha : 1 ≤ a)
    (hT : T = ⌈2 * a * (S : ℝ) ^ 2⌉₊) :
    3 * (scaleU S T : ℝ) + 6 * (scaleV T : ℝ) + 2 * logb 2 T ≤ 40 * √(a * S) := by
  have hs : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hp : (0 : ℝ) < S := by linarith
  have ha' : 0 < a := by linarith
  let x := √(a * S)
  have hx2 : x ^ 2 = a * S := sq_sqrt (by positivity)
  have hxs : (S : ℝ) ≤ x ^ 2 := by rw [hx2]; nlinarith
  have hx : 1 ≤ x := one_le_sqrt.mpr (by nlinarith)
  have hxp : 0 < x := by linarith
  have ht : 0 < (T : ℝ) := by
    rw [hT]
    exact lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
  have hts : (T : ℝ) ≤ 9 / 4 * x ^ 2 * S := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 2 * a * (S : ℝ) ^ 2 by positivity)
    have h4 : 4 ≤ a * (S : ℝ) ^ 2 := by
      nlinarith only [hs, mul_le_mul_of_nonneg_right ha (sq_nonneg (S : ℝ))]
    rw [hT, hx2]
    linarith only [hc, h4]
  have htx : (T : ℝ) ≤ 9 / 4 * x ^ 4 := by
    linarith only [hts, mul_le_mul_of_nonneg_left hxs (sq_nonneg x)]
  have hu : (scaleU S T : ℝ) ≤ 15 / 4 * x + 1 := by
    apply scaleU_le (by positivity)
    apply (div_le_iff₀ hp).2
    linarith only [hts, mul_nonneg (sq_nonneg x) hp.le]
  have hv : (scaleV T : ℝ) ≤ 11 / 4 * x + 1 := by
    apply scaleV_le (by positivity)
    linarith only [htx, show 0 ≤ x ^ 4 by positivity]
  have hl := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ht htx
  rw [logb_mul (by norm_num) (by positivity), logb_pow] at hl
  norm_num at hl
  linarith only [hu, hv, hl, hxp, sided_log_scale hx]

/-- The integer characterization identifies scaleV with the least terminal index. -/
theorem scaleV_le_iff {T v : ℕ} : scaleV T ≤ v ↔ 24 * T ≤ v ^ 4 := by
  constructor
  · intro hv
    exact (scaleV_fourth T).trans (Nat.pow_le_pow_left hv 4)
  · intro h
    have h' : 24 * (T : ℝ) ≤ (v : ℝ) ^ 4 := by exact_mod_cast h
    apply Nat.ceil_le.mpr
    rw [sqrt_le_iff, sqrt_le_iff]
    exact ⟨by positivity, sq_nonneg _, by linarith only [h']⟩

private theorem ordinary_uv {S T : ℕ} (hS : 0 < S) (hT : T = 12 * S ^ 2) :
    (scaleU S T : ℝ) ≤ 17 / 2 * √S + 1 ∧
    (scaleV T : ℝ) ≤ 25 / 6 * √S + 1 := by
  have hp : (0 : ℝ) < S := by exact_mod_cast hS
  have ht : (T : ℝ) = 12 * (S : ℝ) ^ 2 := by exact_mod_cast hT
  constructor
  · apply scaleU_le (by positivity)
    apply (div_le_iff₀ hp).2
    rw [mul_pow, sq_sqrt hp.le]
    linarith only [ht, sq_nonneg (S : ℝ)]
  · apply scaleV_le (by positivity)
    rw [mul_pow, show (√(S : ℝ)) ^ 4 = (S : ℝ) ^ 2 by
      rw [show 4 = 2 * 2 by norm_num, pow_mul, sq_sqrt hp.le]]
    linarith only [ht, sq_nonneg (S : ℝ)]

/-- Thus the main construction applies for every S ≥ 32 in the graph case. -/
theorem ordinary_w_le {S T : ℕ} (hS : 32 ≤ S) (hT : T = 12 * S ^ 2) :
    2 * scaleU S T + scaleV T ≤ 4 * S := by
  obtain ⟨hu, hv⟩ := ordinary_uv (by omega) hT
  have hs : (32 : ℝ) ≤ S := by exact_mod_cast hS
  have hr : 11 / 2 ≤ √(S : ℝ) := le_sqrt_of_sq_le (by linarith)
  have h := mul_le_mul_of_nonneg_right hr (sqrt_nonneg (S : ℝ))
  have hw : 2 * (scaleU S T : ℝ) + scaleV T ≤ 4 * (S : ℝ) := by
    linarith only [hu, hv, h, hr, sq_sqrt (show 0 ≤ (S : ℝ) by positivity)]
  exact_mod_cast hw

/-- The lower bound needed in the circuit count also covers higher uniformities. -/
theorem ordinary_w_ge {S T : ℕ} (hS : 0 < S) (hT : 12 * S ^ 2 ≤ T) :
    21 * √(S : ℝ) ≤ 2 * (scaleU S T : ℝ) + scaleV T := by
  have hp : (0 : ℝ) < S := by exact_mod_cast hS
  have ht : 12 * (S : ℝ) ^ 2 ≤ T := by exact_mod_cast hT
  have hu : 169 / 20 * √(S : ℝ) ≤ scaleU S T := by
    apply le_trans _ (show √(6 * (T : ℝ) / S) ≤ scaleU S T from Nat.le_ceil _)
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ hp).2
    rw [mul_pow, sq_sqrt hp.le]
    linarith only [ht, sq_nonneg (S : ℝ)]
  have hv : 41 / 10 * √(S : ℝ) ≤ scaleV T := by
    apply le_trans _ (show √(√(24 * (T : ℝ))) ≤ scaleV T from Nat.le_ceil _)
    apply le_sqrt_of_sq_le
    apply le_sqrt_of_sq_le
    rw [mul_pow, sq_sqrt hp.le]
    linarith only [ht, sq_nonneg (S : ℝ)]
  linarith only [hu, hv]

/-- §6, graph parameters before the threshold product is inserted. -/
theorem ordinary_scale_parameters {S T : ℕ} (hS : 32 ≤ S) (hT : T = 12 * S ^ 2) :
    2 + 3 * (2 * (scaleU S T : ℝ) + scaleV T) + 3 * scaleV T + 2 * logb 2 T
      ≤ 84 * √(S : ℝ) := by
  obtain ⟨hu, hv⟩ := ordinary_uv (by omega) hT
  have hs : (32 : ℝ) ≤ S := by exact_mod_cast hS
  have hp : (0 : ℝ) < S := by linarith
  have ht : (T : ℝ) = 12 * (S : ℝ) ^ 2 := by exact_mod_cast hT
  have h12 := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 12) (by norm_num : (12 : ℝ) ≤ 2 ^ 4)
  rw [log₂_pow_two] at h12
  norm_num at h12
  have hl : logb 2 T ≤ 4 + 2 * logb 2 S := by
    rw [ht, logb_mul (by norm_num) (by positivity), logb_pow]
    norm_num
    exact h12
  linarith only [hu, hv, hl, ordinary_log_scale hs]

/-- The sided degree bound from the estimate on the terminal product D. -/
theorem sided_scale {S T w : ℕ} {a D : ℝ} (hS : 2 ≤ S) (ha : 1 ≤ a)
    (hT : T = ⌈2 * a * (S : ℝ) ^ 2⌉₊) (hw : w = scaleU S T + scaleV T)
    (hprod : logb 2 D ≤ 2 * (w : ℝ) + 3 * scaleV T + 2 * logb 2 T) :
    (2 : ℝ) ^ (S + w) * D ≤ 2 ^ ((S : ℝ) + 40 * √(a * S)) := by
  rcases le_or_gt D 0 with hd | hd
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd).trans (by positivity)
  apply (logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mp
  rw [logb_mul (by positivity) hd.ne', log₂_pow_two]
  have hw' : (w : ℝ) = (scaleU S T : ℝ) + scaleV T := by exact_mod_cast hw
  rw [Nat.cast_add]
  linarith only [hprod, hw', sided_scale_parameters hS ha hT]

/-- Λ in the symmetric graph construction. -/
noncomputable def graphScaleBase : ℝ := 4 * (135 / 16 : ℝ) ^ (1 / 16 : ℝ)

theorem graphScaleBase_ge_four : 4 ≤ graphScaleBase := by
  have h := one_le_rpow (by norm_num : (1 : ℝ) ≤ 135 / 16) (by norm_num : (0 : ℝ) ≤ 1 / 16)
  unfold graphScaleBase
  linarith

private theorem graphScaleBase_pos : 0 < graphScaleBase := by
  linarith [graphScaleBase_ge_four]

theorem graphScaleBase_pow : graphScaleBase ^ 16 = 36238786560 := by
  unfold graphScaleBase
  rw [mul_pow, ← rpow_mul_natCast (by norm_num)]
  norm_num

/-- Certify the eight displayed digits of Λ by exact rational arithmetic. -/
theorem graphScaleBase_digits :
    4.57033835 < graphScaleBase ∧ graphScaleBase < 4.57033836 := by
  constructor
  · apply (pow_lt_pow_iff_left₀ (by norm_num) graphScaleBase_pos.le (by decide : (16 : ℕ) ≠ 0)).mp
    rw [graphScaleBase_pow]
    norm_num
  · apply (pow_lt_pow_iff_left₀ graphScaleBase_pos.le (by norm_num) (by decide : (16 : ℕ) ≠ 0)).mp
    rw [graphScaleBase_pow]
    norm_num

theorem graphScaleBase_bounds :
    4.570338 < graphScaleBase ∧ graphScaleBase < 4.570339 := by
  obtain ⟨hl, hu⟩ := graphScaleBase_digits
  constructor <;> linarith

theorem graphScaleBase_log :
    logb 2 graphScaleBase = 2 + logb 2 (5 / 3) / 16 + logb 2 (3 / 2) / 4 := by
  have h4 := log₂_pow_two 2
  norm_num at h4
  unfold graphScaleBase
  rw [logb_mul (by norm_num) (by positivity), h4, logb_rpow_eq_mul_logb_of_pos (by norm_num),
    show (135 / 16 : ℝ) = (5 / 3) * (3 / 2) ^ 4 by norm_num,
    logb_mul (by norm_num) (by norm_num), logb_pow]
  push_cast
  ring

private theorem ceil_log_cost {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) (hy' : y ≤ 2) :
    (⌈x⌉₊ : ℝ) * logb 2 y ≤ x * logb 2 y + 1 := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have h := logb_le_logb_of_le hb (zero_lt_one.trans_le hy) hy'
  rw [logb_self_eq_one hb] at h
  linarith only [h, mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hx).le (logb_nonneg hb hy)]

/-- Both rounded coordinate counts together cost at most two binary digits. -/
theorem ordinary_rounding {S P R b w : ℕ}
    (hP : P = ⌈(S : ℝ) / 16⌉₊) (hR : R = ⌈(S : ℝ) / 4⌉₊) (hb : b = 2 * S + P + w) :
    logb 2 ((2 : ℝ) ^ b * (3 / 2) ^ R * (5 / 6) ^ P)
      ≤ S * logb 2 graphScaleBase + w + 2 := by
  have hp := ceil_log_cost (show 0 ≤ (S : ℝ) / 16 by positivity)
    (show (1 : ℝ) ≤ 5 / 3 by norm_num) (by norm_num)
  have hr := ceil_log_cost (show 0 ≤ (S : ℝ) / 4 by positivity)
    (show (1 : ℝ) ≤ 3 / 2 by norm_num) (by norm_num)
  rw [← hP] at hp
  rw [← hR] at hr
  have h53 : logb 2 (5 / 3) = 1 + logb 2 (5 / 6) := by
    rw [show (5 / 3 : ℝ) = 2 * (5 / 6) by norm_num,
      logb_mul (by norm_num) (by norm_num), logb_self_eq_one (by norm_num)]
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
    log₂_pow_two, logb_pow, logb_pow, graphScaleBase_log, hb]
  push_cast
  rw [h53] at hp ⊢
  linarith only [hp, hr]

/-- The §6 degree bound for d = 2 before taking the integer part. -/
theorem ordinary_scale {S T w P R b : ℕ} {D : ℝ} (hS : 32 ≤ S) (hT : T = 12 * S ^ 2)
    (hw : w = 2 * scaleU S T + scaleV T)
    (hP : P = ⌈(S : ℝ) / 16⌉₊) (hR : R = ⌈(S : ℝ) / 4⌉₊) (hb : b = 2 * S + P + w)
    (hprod : logb 2 D ≤ 2 * (w : ℝ) + 3 * scaleV T + 2 * logb 2 T) :
    (2 : ℝ) ^ b * (3 / 2) ^ R * (5 / 6) ^ P * D
      ≤ graphScaleBase ^ S * 2 ^ (84 * √(S : ℝ)) := by
  have hbase := graphScaleBase_pos
  rcases le_or_gt D 0 with hd | hd
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd).trans (by positivity)
  apply (logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mp
  rw [logb_mul (by positivity) hd.ne', logb_mul (pow_pos hbase S).ne' (by positivity),
    logb_pow 2 graphScaleBase, logb_rpow (by norm_num) (by norm_num)]
  have hw' : (w : ℝ) = 2 * (scaleU S T : ℝ) + scaleV T := by exact_mod_cast hw
  linarith only [hprod, hw', ordinary_rounding hP hR hb, ordinary_scale_parameters hS hT]

/-- The small-S fallback estimate in §6. -/
theorem ordinary_fallback_log {S : ℝ} (hS : 0 < S) (hsmall : S < 32) :
    √S * logb 2 (8 * S ^ 2 / graphScaleBase) < 66 := by
  have hbase := graphScaleBase_pos
  have hr : √S < 6 := sqrt_lt' (by norm_num) |>.mpr (by linarith)
  have hx : 8 * S ^ 2 / graphScaleBase ≤ 2 ^ 11 := by
    apply (div_le_iff₀ hbase).mpr
    have hs := pow_le_pow_left₀ hS.le hsmall.le 2
    linarith only [hs, graphScaleBase_ge_four]
  have hl := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hx
  rw [log₂_pow_two] at hl
  norm_num at hl
  linarith only [hr, mul_le_mul_of_nonneg_left hl (sqrt_nonneg S)]

theorem ordinary_fallback_scale {S : ℕ} (hS : 2 ≤ S) (hsmall : S < 32) :
    (8 * (S : ℝ) ^ 2) ^ S ≤ graphScaleBase ^ S * 2 ^ (84 * √(S : ℝ)) := by
  have hp : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hs : (S : ℝ) < 32 := by exact_mod_cast hsmall
  have hbase := graphScaleBase_pos
  have hl := ordinary_fallback_log hp hs
  rw [logb_div (by positivity) hbase.ne'] at hl
  have h := mul_le_mul_of_nonneg_left hl.le (sqrt_nonneg (S : ℝ))
  rw [← mul_assoc, ← sq, sq_sqrt hp.le] at h
  apply (logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mp
  rw [logb_pow, logb_mul (pow_pos hbase S).ne' (by positivity), logb_pow 2 graphScaleBase,
    logb_rpow (by norm_num) (by norm_num)]
  linarith only [h, sqrt_nonneg (S : ℝ)]

end Thresholds
