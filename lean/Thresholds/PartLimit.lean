import Thresholds.PartBounds

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Partite
open Filter Topology Real

/-- Interpolation between base four and the unrestricted base. -/
theorem level_rate {d : ℕ} (hd : 2 ≤ d) {J : ℕ → ℕ} {ρ c : ℝ}
    (hJ : ∀ᶠ S : ℕ in atTop, J S ≤ S)
    (hr : Tendsto (fun S => (J S:ℝ)/S) atTop (𝓝 ρ))
    (hc : 4 * (graphScaleBase/4)^ρ < c) :
    ∀ᶠ S : ℕ in atTop, (level d S (J S):ℝ) < c^S := by
  obtain ⟨C,_,hb⟩ := level_upper hd
  have hl : 0 < graphScaleBase/4 := by linarith [graphScaleBase_ge_four]
  have ht := (hr.const_mul (log (graphScaleBase/4))).rexp.const_mul 4
  have hu := ((Clean.clean_decay C).const_mul (log 2)).rexp
  have hv : Tendsto (fun S : ℕ => 4 * (graphScaleBase/4)^((J S:ℝ)/S) *
      (2:ℝ)^(C/√S)) atTop (𝓝 (4 * (graphScaleBase/4)^ρ)) := by
    simpa only [rpow_def_of_pos hl,rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      mul_zero,exp_zero,mul_one] using ht.mul hu
  filter_upwards [hv.eventually_lt_const hc,hJ,eventually_ge_atTop 2] with S hs hj hS
  apply (hb S (J S) hS hj).trans_lt
  have hp := pow_lt_pow_left₀ hs (by positivity) (show S ≠ 0 by omega)
  have h₀ : 0 < (S:ℝ) := by positivity
  have hC : C/√S*(S:ℝ) = C*√S := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_sqrt]
  rw [mul_pow, mul_pow, ← rpow_mul_natCast hl.le, div_mul_cancel₀ _ h₀.ne', rpow_natCast,
    ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),hC,div_pow] at hp
  rwa [show (4:ℝ)^S * (graphScaleBase^J S/4^J S) =
      4^(S-J S)*graphScaleBase^J S by
    rw [show (4:ℝ)^S = 4^(S-J S)*4^J S by rw [← pow_add,Nat.sub_add_cancel hj]]
    field_simp] at hp

theorem sublinear_level {d : ℕ} (hd : 2 ≤ d) {J : ℕ → ℕ} {c : ℝ}
    (hr : Tendsto (fun S => (J S:ℝ)/S) atTop (𝓝 0)) (hc : 4 < c) :
    ∀ᶠ S : ℕ in atTop, (level d S (J S):ℝ) < c^S := by
  refine level_rate hd ?_ hr (by simpa using hc)
  filter_upwards [hr.eventually_lt_const zero_lt_one, eventually_gt_atTop 0] with S h hS
  rw [div_lt_iff₀ (by positivity : 0 < (S:ℝ)), one_mul] at h
  exact_mod_cast h.le

end Thresholds.Partite

