import Thresholds.MultiAsymptotic

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi
open Real Filter

/-- The ceiling costs at most one extra copy of n^β, even when β is zero. -/
theorem cutoff {β γ A : ℝ} (hb : 0 ≤ β) (hlt : β < γ) (hg : γ < 1) (hA : 0 < A)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ A * (n:ℝ)^β ≤ k ∧
      (k:ℝ) ≤ δ * (n:ℝ)^γ := by
  have h := ((tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
    (lt_min hd zero_lt_one)
  filter_upwards [h.eventually (eventually_ge_atTop (A+1)), eventually_gt_atTop 0] with n hn hn'
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn')
  have hu : A * (n:ℝ)^β + 1 ≤ min δ 1 * (n:ℝ)^γ := by
    calc
      _ ≤ (A+1) * (n:ℝ)^β := by
        rw [add_mul, one_mul]
        exact add_le_add le_rfl (one_le_rpow h1 hb)
      _ ≤ min δ 1 * (n:ℝ)^(γ-β) * (n:ℝ)^β :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by rw [mul_assoc, ← rpow_add (by positivity), sub_add_cancel]
  refine ⟨⌈A * (n:ℝ)^β⌉₊, Nat.ceil_pos.mpr (by positivity), Nat.ceil_le.mpr ?_, Nat.le_ceil _, ?_⟩
  · refine ((le_add_of_nonneg_right zero_le_one).trans hu).trans ?_
    exact (mul_le_of_le_one_left (by positivity) (min_le_right δ 1)).trans
      ((rpow_le_rpow_of_exponent_le h1 hg.le).trans_eq (rpow_one _))
  · exact ((Nat.ceil_lt_add_one (by positivity)).le.trans hu).trans
      (mul_le_mul_of_nonneg_right (min_le_left δ 1) (by positivity))

theorem log_power {γ A : ℝ} (hg : 0 < γ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A * Real.log n ≤ (n:ℝ)^γ := by
  have h := (isLittleO_log_rpow_atTop hg).bound (inv_pos.mpr hA)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^γ),
    ← div_eq_inv_mul] at hn
  exact (le_div_iff₀' hA).mp ((le_abs_self _).trans hn)

end Thresholds.Multi
