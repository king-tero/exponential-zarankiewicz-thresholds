import Thresholds.SidedUniform

/-! Size and edge count after choosing the field slightly above the real root. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Colour
open Real

/-- The margin in q absorbs the relative error in the number of vertices. -/
theorem large_enough {n s q N : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 0 < δ)
    (hd' : δ ≤ 1/2) (hlo : (1+δ) * (n : ℝ)^(1/(s : ℝ)) ≤ q)
    (hv : 2 / √(q : ℝ) ≤ δ)
    (hN : |(N : ℝ) - (q : ℝ)^s| ≤ 2*(q : ℝ)^s / √(q : ℝ)) : n ≤ N := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hm : 0 ≤ 1 - δ := by linarith
  have hmargin : 1 ≤ (1-δ) * (1+δ)^s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ 1+δ) hs) hm)
    linarith only [mul_nonneg hd.le (show 0 ≤ 1-2*δ by linarith), mul_nonneg (sq_nonneg δ) hm]
  have hq := pow_le_pow_left₀ (by positivity) hlo s
  rw [mul_pow, ← rpow_mul_natCast hn'.le, one_div_mul_cancel hs'.ne', rpow_one] at hq
  apply (Nat.cast_le (α := ℝ)).mp
  calc
    (n : ℝ) ≤ (1-δ) * (1+δ)^s * n := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmargin hn'.le
    _ ≤ (1-δ) * (q : ℝ)^s := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hq hm
    _ ≤ (N : ℝ) := by
      have herr := mul_le_mul_of_nonneg_right hv (pow_nonneg (Nat.cast_nonneg q) s)
      rw [div_mul_eq_mul_div] at herr
      linarith only [herr, (abs_le.mp hN).1]

/-- Transfer the edge count for one colour, including the loss of the diagonal. -/
theorem graph_density {n s q E : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 0 < δ)
    (hd' : δ ≤ 1/2) (hx : 1/δ ≤ (n : ℝ)^(1/(s : ℝ)))
    (hhi : (q : ℝ) ≤ (1+δ)^2 * (n : ℝ)^(1/(s : ℝ))) (he : n*(n-1) ≤ 2*q*E) :
    (1/2-2*δ) * (n : ℝ)^(2-1/(s : ℝ)) ≤ (E : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hx' : (n : ℝ)^(1/(s : ℝ)) ≤ n := by
    refine (rpow_le_rpow_of_exponent_le hn' ?_).trans_eq (rpow_one _)
    exact (div_le_iff₀ (zero_lt_one.trans_le hs')).mpr (by simpa only [one_mul])
  have hdiag := (div_le_iff₀ hd).mp (hx.trans hx')
  have hδ : 2 * (1+δ)^2 * (1/2-2*δ) ≤ 1-δ := by
    have h₁ := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (1+δ)^2 by nlinarith) hd.le
    have h₂ := mul_le_mul_of_nonneg_left (show δ ≤ 1 by linarith) hd.le
    linarith only [h₁, h₂]
  have he' := (Nat.cast_le (α := ℝ)).mpr he
  rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at he'
  apply le_of_mul_le_mul_left _ (show 0 < 2 * ((1+δ)^2 * (n : ℝ)^(1/(s : ℝ))) by positivity)
  calc
    _ = 2 * (1+δ)^2 * (1/2-2*δ) * ((n : ℝ)^(1/(s : ℝ)) * (n : ℝ)^(2-1/(s : ℝ))) := by ring
    _ = 2 * (1+δ)^2 * (1/2-2*δ) * (n : ℝ)^2 := by
      rw [← rpow_add (zero_lt_one.trans_le hn'), show (1 : ℝ)/s + (2-1/s) = 2 by ring, rpow_two]
    _ ≤ (1-δ) * (n : ℝ)^2 := mul_le_mul_of_nonneg_right hδ (sq_nonneg _)
    _ ≤ (n : ℝ) * ((n : ℝ)-1) := by
      linarith only [mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg n)]
    _ ≤ _ := he'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi
      (by norm_num : (0 : ℝ) ≤ 2)) (Nat.cast_nonneg _))

end Thresholds.Colour
