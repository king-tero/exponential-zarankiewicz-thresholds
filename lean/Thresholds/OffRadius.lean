import Thresholds.OffDefs

/-! The sixteenth-moment threshold for the density radius. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Off

theorem radius {p q s M R : ℕ} (hp : 2^10 ≤ p) (hq : q = p^64)
    (hM : M ≤ p^(64*s)) (hR : R = p^(36*s+33)) :
    (4*(q : ℝ))^16 * (18*16^16*(M : ℝ)^9/(q : ℝ)^8) < (R : ℝ)^16 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hm : (M : ℝ) ≤ (p : ℝ)^(64*s) := by exact_mod_cast hM
  have hc : (4 : ℝ)^16 * 18 * 16^16 < (p : ℝ)^16 := by
    calc
      _ < ((2 : ℝ)^10)^16 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp) _
  rw [hq, hR, Nat.cast_pow, Nat.cast_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  calc
    _ ≤ (4*(p : ℝ)^64)^16 * (18*16^16*((p : ℝ)^(64*s))^9) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hm _) (by positivity)) (by positivity)
    _ = (4 : ℝ)^16 * 18 * 16^16 * (p : ℝ)^(64*16 + (64*s)*9) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]
      ring
    _ < (p : ℝ)^16 * (p : ℝ)^(64*16 + (64*s)*9) :=
      mul_lt_mul_of_pos_right hc (by positivity)
    _ = _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

end Thresholds.Off
