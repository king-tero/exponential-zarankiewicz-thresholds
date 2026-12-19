import Thresholds.HardDefs

/-! Inverting the logarithmic bound on the size of an independent set. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Hard

open Filter Real

private theorem log_le_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ √x := by
  have h := log_le_sub_one_of_pos (show 0 < √x / 2 by positivity)
  rw [log_div (by positivity) (by norm_num), log_sqrt hx.le] at h
  linarith only [h, log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

/-- The implication holds for every n at least both 2 and the initial cutoff. -/
theorem invert_of_le {s : ℕ} (hs : 2 ≤ s) {A : ℝ} (hA : 1 ≤ A)
    {N₀ n N : ℕ} (hn₀ : N₀ ≤ n) (hn : 2 ≤ n)
    (h : N₀ ≤ N → (N : ℝ) ^ (1 / (s : ℝ)) * log N ≤ A * n) :
    (N : ℝ) ≤ A ^ s * ((n : ℝ) / log n) ^ s := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans hn₁
  have hlog := log_pos hn₁
  rw [← mul_pow, ← mul_div_assoc]
  rcases le_total n N with hN | hN
  · have hroot : (N : ℝ) ^ (1 / (s : ℝ)) ≤ A * n / log n := by
      apply (le_div_iff₀ hlog).mpr
      exact (mul_le_mul_of_nonneg_left (log_le_log hnpos (Nat.cast_le.mpr hN))
        (by positivity)).trans (h (hn₀.trans hN))
    have hpow := pow_le_pow_left₀ (by positivity) hroot s
    rwa [one_div, rpow_inv_natCast_pow (Nat.cast_nonneg N) (by omega)] at hpow
  · have hsqrt : √(n : ℝ) ≤ A * n / log n := by
      apply (le_div_iff₀ hlog).mpr
      calc
        _ ≤ √(n : ℝ) * √(n : ℝ) :=
          mul_le_mul_of_nonneg_left (log_le_sqrt hnpos) (sqrt_nonneg _)
        _ = n := mul_self_sqrt hnpos.le
        _ ≤ A * n := le_mul_of_one_le_left hnpos.le hA
    calc
      (N : ℝ) ≤ n := Nat.cast_le.mpr hN
      _ = √(n : ℝ) ^ 2 := (sq_sqrt hnpos.le).symm
      _ ≤ √(n : ℝ) ^ s := pow_le_pow_right₀ (one_le_sqrt.mpr hn₁.le) hs
      _ ≤ _ := pow_le_pow_left₀ (sqrt_nonneg _) hsqrt s

theorem invert {s : ℕ} (hs : 2 ≤ s) {A : ℝ} (hA : 1 ≤ A) (N₀ : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ N : ℕ,
      (N₀ ≤ N → (N : ℝ) ^ (1 / (s : ℝ)) * Real.log N ≤ A * n) →
        (N : ℝ) ≤ A ^ s * ((n : ℝ) / Real.log n) ^ s := by
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 2] with n hn₀ hn N
  exact invert_of_le hs hA hn₀ hn

end Thresholds.Hard
