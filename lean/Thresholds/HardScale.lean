import Thresholds.HardDefs

/-! Choice of the activity and logarithmic parameter for the hard-core estimate. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Hard
open Filter Real

theorem parameters {s : ℕ} (hs : 2 ≤ s) {C : ℝ} (hC : 1 ≤ C)
    {N : ℕ} (hn : 1 ≤ N) (hN : 32*C*(s : ℝ) ≤ log (N : ℝ)) :
      let v := (1 : ℝ)-1/(s : ℝ)
      let D := 2*C*(N : ℝ)^v
      ∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < b ∧ 0 < D ∧
        2*b*Real.exp b ≤ a*D ∧ 2*a*C*D^v ≤ 1 ∧ Real.log (N : ℝ) ≤ 4*s*b := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ : (0 : ℝ) < s := by linarith
  have hC₀ := zero_lt_one.trans_le hC
  have h2C : 1 ≤ 2*C := by linarith
  let v := (1 : ℝ)-1/(s : ℝ)
  have hv : 1/2 ≤ v := by
    unfold v
    linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hs']
  have hv₀ : 0 ≤ v := by linarith
  let D := 2*C*(N : ℝ)^v
  let b := log D / (2*(s : ℝ))
  have hn' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le h2C (one_le_rpow hn' hv₀)
  have hD₀ := zero_lt_one.trans_le hD
  have hlog : log (N : ℝ) ≤ 4*s*b := by
    calc
      _ ≤ 2 * (v * log (N : ℝ)) := by
        linarith only [mul_le_mul_of_nonneg_right hv (log_nonneg hn')]
      _ ≤ 2 * log D := by
        unfold D
        rw [log_mul (by positivity) (by positivity), log_rpow hn₀]
        linarith only [log_nonneg h2C]
      _ = 4*s*b := by unfold b; field_simp; ring
  have hbig : 8*C ≤ b := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*(s : ℝ) by positivity)
    linarith only [hN, hlog]
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hbig
  have hbexp : 4*C*b ≤ exp b := by
    linarith only [hb, mul_le_mul_of_nonneg_right hbig hb.le, quadratic_le_exp_of_nonneg hb.le]
  have he : exp b * exp b * D^v = D := by
    rw [← exp_add, show b+b = log D * (1/(s : ℝ)) by unfold b; ring,
      ← rpow_def_of_pos hD₀, ← rpow_add hD₀, show 1/(s : ℝ) + v = 1 by unfold v; ring, rpow_one]
  have hz : 1 ≤ 2*C*D^v := one_le_mul_of_one_le_of_one_le h2C (one_le_rpow hD hv₀)
  have hz₀ := zero_lt_one.trans_le hz
  refine ⟨1/(2*C*D^v), b, one_div_pos.mpr hz₀, ?_, hb, hD₀, ?_, ?_, hlog⟩
  · exact (div_le_iff₀ hz₀).mpr (by simpa only [one_mul])
  · rw [one_div, inv_mul_eq_div, le_div_iff₀ hz₀]
    calc
      _ = 4*C*b * exp b * D^v := by ring
      _ ≤ exp b * exp b * D^v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbexp (exp_pos _).le) (by positivity)
      _ = D := he
  · calc
      _ = 1/(2*C*D^v) * (2*C*D^v) := by ring
      _ ≤ 1 := (one_div_mul_cancel hz₀.ne').le

end Thresholds.Hard
