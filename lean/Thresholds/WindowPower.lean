import Thresholds.WindowDefs

/-! Bounding a power sum by the total excess above a common threshold. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window
open Real Finset

private theorem power_excess {x M R α : ℝ} (hpow : 1 ≤ α)
    (hm : 0 ≤ M) (h : M < x) (hr : x ≤ R) :
    x ^ α - M ^ α ≤ α * R ^ (α-1) * (x-M) := by
  have hx := hm.trans_lt h
  have ht := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ M / x - 1 by linarith only [div_nonneg hm hx.le]) hpow
  rw [add_sub_cancel, div_rpow hm hx.le] at ht
  calc
    _ ≤ x ^ α - (1 + α * (M / x - 1)) * x ^ α :=
      sub_le_sub_left ((le_div_iff₀ (by positivity)).mp ht) _
    _ = α * x ^ (α-1) * (x-M) := by
      rw [rpow_sub hx, rpow_one]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hx.le hr (sub_nonneg.mpr hpow))
        (zero_le_one.trans hpow)) (sub_nonneg.mpr h.le)

theorem power_sum {X : Type*} [Fintype X] {f : X → ℝ} {M B R α : ℝ}
    (hpow : 1 ≤ α) (hm : 0 ≤ M) (hR0 : 0 ≤ R) (hf : ∀ x, 0 ≤ f x) (hR : ∀ x, f x ≤ R)
    (hsum : ∀ U : Finset X, ∑ x ∈ U, f x ≤ U.card * M + B) :
    ∑ x, (f x)^α ≤ Fintype.card X * M^α + α * R^(α-1) * B := by
  have ha := zero_le_one.trans hpow
  have he : (∑ x, if M < f x then f x - M else 0) ≤ B := by
    rw [← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_le_iff_le_add']
    exact hsum _
  have hp (x : X) :
      (f x)^α ≤ M^α + α * R^(α-1) * (if M < f x then f x - M else 0) := by
    split
    · rename_i h
      exact sub_le_iff_le_add'.mp (power_excess hpow hm h (hR x))
    · rename_i h
      rw [mul_zero, add_zero]
      exact rpow_le_rpow (hf x) (le_of_not_gt h) ha
  refine (sum_le_sum (s := univ) fun x _ => hp x).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))

end Thresholds.Window
