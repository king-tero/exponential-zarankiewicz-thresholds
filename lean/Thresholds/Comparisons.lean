import Thresholds.Scale

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds
open Real

/-- Binary logarithm bounds certified by integer powers. -/
private theorem comparison_logs :
    569 / 359 < logb 2 3 ∧ logb 2 3 < 485 / 306 ∧
    65 / 28 < logb 2 5 ∧ logb 2 5 < 137 / 59 := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have h₁ := logb_lt_logb hb (by positivity) (show (2 : ℝ) ^ 569 < 3 ^ 359 by
    exact_mod_cast (show (2 : ℕ) ^ 569 < 3 ^ 359 by decide +kernel))
  have h₂ := logb_lt_logb hb (by positivity) (show (3 : ℝ) ^ 306 < 2 ^ 485 by
    exact_mod_cast (show (3 : ℕ) ^ 306 < 2 ^ 485 by decide +kernel))
  have h₃ := logb_lt_logb hb (by positivity) (show (2 : ℝ) ^ 65 < 5 ^ 28 by norm_num)
  have h₄ := logb_lt_logb hb (by positivity) (show (5 : ℝ) ^ 59 < 2 ^ 137 by norm_num)
  rw [logb_pow, logb_pow, logb_self_eq_one hb] at h₁ h₂ h₃ h₄
  norm_num at h₁ h₂ h₃ h₄
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem ordinary_gap :
    0.977609 < logb 2 9 - logb 2 graphScaleBase ∧
      logb 2 9 - logb 2 graphScaleBase < 0.977665 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := comparison_logs
  rw [graphScaleBase_log, logb_div (by norm_num) (by norm_num),
    logb_div (by norm_num) (by norm_num), logb_self_eq_one (by norm_num),
    show (9 : ℝ) = 3 ^ 2 by norm_num, logb_pow]
  push_cast
  constructor <;> linarith

private theorem log_difference {a b : ℝ} (ha : 0 < a) (s : ℕ) (k : ℝ) :
    logb 2 (b ^ s) - logb 2 (a ^ s * (2 : ℝ) ^ (k * √(s : ℝ))) =
      √(s : ℝ) * (√(s : ℝ) * (logb 2 b - logb 2 a) - k) := by
  rw [logb_pow, logb_mul (pow_pos ha s).ne' (by positivity), logb_pow,
    logb_rpow (by norm_num) (by norm_num), mul_sub, ← mul_assoc, ← sq,
    sq_sqrt (Nat.cast_nonneg s)]
  ring

private theorem above_crossover {a b r k : ℝ} {s : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hl : r < logb 2 b - logb 2 a) (hs : (k / r) ^ 2 < s) :
    a ^ s * (2 : ℝ) ^ (k * √(s : ℝ)) < b ^ s := by
  have hs0 : 0 < √(s : ℝ) := sqrt_pos_of_pos ((sq_nonneg _).trans_lt hs)
  have hgap : k < √(s : ℝ) * (logb 2 b - logb 2 a) :=
    ((div_lt_iff₀ hr).mp (lt_sqrt_of_sq_lt hs)).trans (mul_lt_mul_of_pos_left hl hs0)
  apply (logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mp
  rw [← sub_pos, log_difference ha]
  exact mul_pos hs0 (sub_pos.mpr hgap)

private theorem below_crossover {a b r k : ℝ} {s : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hk : 0 < k) (hu : logb 2 b - logb 2 a < r)
    (hs : 0 < s) (ht : (s : ℝ) < (k / r) ^ 2) :
    b ^ s < a ^ s * (2 : ℝ) ^ (k * √(s : ℝ)) := by
  have hs0 : 0 < √(s : ℝ) := sqrt_pos_of_pos (by exact_mod_cast hs)
  have hgap : √(s : ℝ) * (logb 2 b - logb 2 a) < k :=
    (mul_lt_mul_of_pos_left hu hs0).trans ((lt_div_iff₀ hr).mp ((sqrt_lt' (div_pos hk hr)).mpr ht))
  apply (logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mp
  rw [← sub_neg, log_difference ha]
  exact mul_neg_of_pos_of_neg hs0 (sub_neg.mpr hgap)

/-- The sided threshold first falls below 3^s at s = 4676. -/
theorem sided_crossover {s : ℕ} (hs : 4676 ≤ s) :
    (2 : ℝ) ^ ((s : ℝ) + 40 * √(s : ℝ)) < (3 : ℝ) ^ s := by
  rw [rpow_add (by norm_num), rpow_natCast]
  apply above_crossover (r := 210 / 359) (by norm_num) (by norm_num) (by norm_num)
  · rw [logb_self_eq_one (by norm_num)]
    linarith only [comparison_logs.1]
  · exact lt_of_lt_of_le (by norm_num) (show (4676 : ℝ) ≤ s by exact_mod_cast hs)

theorem sided_before_crossover {s : ℕ} (hs : 0 < s) (ht : s ≤ 4675) :
    (3 : ℝ) ^ s < (2 : ℝ) ^ ((s : ℝ) + 40 * √(s : ℝ)) := by
  rw [rpow_add (by norm_num), rpow_natCast]
  refine below_crossover (r := 179 / 306) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ hs ?_
  · rw [logb_self_eq_one (by norm_num)]
    linarith only [comparison_logs.2.1]
  · exact lt_of_le_of_lt (show (s : ℝ) ≤ 4675 by exact_mod_cast ht) (by norm_num)

/-- The graph threshold first falls below 9^s at s = 7383. -/
theorem ordinary_crossover {s : ℕ} (hs : 7383 ≤ s) :
    graphScaleBase ^ s * (2 : ℝ) ^ (84 * √(s : ℝ)) < (9 : ℝ) ^ s := by
  apply above_crossover (by linarith [graphScaleBase_ge_four]) (by norm_num)
    (by norm_num) ordinary_gap.1
  exact lt_of_lt_of_le (by norm_num) (show (7383 : ℝ) ≤ s by exact_mod_cast hs)

theorem ordinary_before_crossover {s : ℕ} (hs : 0 < s) (ht : s ≤ 7382) :
    (9 : ℝ) ^ s < graphScaleBase ^ s * (2 : ℝ) ^ (84 * √(s : ℝ)) := by
  apply below_crossover (by linarith [graphScaleBase_ge_four]) (by norm_num)
    (by norm_num) (by norm_num) ordinary_gap.2 hs
  exact lt_of_le_of_lt (show (s : ℝ) ≤ 7382 by exact_mod_cast ht) (by norm_num)

private theorem factorial_tail {b n s : ℕ} (hb : 0 < b) (hn : b ≤ n)
    (h : b ^ n < (n - 1).factorial) (hs : n ≤ s) :
    b ^ s < (s - 1).factorial := by
  induction s, hs using Nat.le_induction with
  | base => exact h
  | succ s hs ih =>
    have hf : s.factorial = s * (s - 1).factorial := by
      have hstep := Nat.factorial_succ (s - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hstep
    rw [pow_succ, Nat.add_sub_cancel, hf, mul_comm]
    exact (Nat.mul_lt_mul_of_pos_left ih hb).trans_le (Nat.mul_le_mul_right _ (hn.trans hs))

theorem three_pow_lt_factorial {s : ℕ} (hs : 9 ≤ s) :
    3 ^ s < (s - 1).factorial :=
  factorial_tail (by decide) (by decide) (by decide +kernel) hs

theorem nine_pow_lt_factorial {s : ℕ} (hs : 26 ≤ s) :
    9 ^ s < (s - 1).factorial :=
  factorial_tail (by decide) (by decide) (by decide +kernel) hs

/-- The strict exponent inequality for the off-diagonal Ramsey bound. -/
theorem ramsey_eta {s : ℝ} (hs : 8 ≤ s) :
    let η := (3 * s - 4) / 8
    s - 1 < 3 * η * (1 - 4 * η / (100 * s)) := by
  dsimp
  have hfrac : 4 * ((3 * s - 4) / 8) / (100 * s) ≤ 3 / 200 :=
    (div_le_iff₀ (by linarith : 0 < 100 * s)).mpr (by linarith)
  have hpos : 0 ≤ 3 * ((3 * s - 4) / 8) := by linarith
  linarith only [hs, mul_le_mul_of_nonneg_left hfrac hpos]

end Thresholds
