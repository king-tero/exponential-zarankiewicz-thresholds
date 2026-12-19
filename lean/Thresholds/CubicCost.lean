import Thresholds.FlexDefs

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Filter Topology Real

/-- Replacing the lower cuts by S leaves a quadratic upper bound on the cost. -/
private theorem cubic_cost (d : ℕ) {T : ℕ → ℕ} {w : ℝ}
    (hw : Tendsto (fun S : ℕ => (flexRows S (T S) : ℝ) / S) atTop (𝓝 w)) :
    Tendsto (fun S : ℕ =>
      ((Colour.budget d S (3*S + flexRows S (T S)) + 3 : ℕ) : ℝ) / (S : ℝ)^3)
      atTop (𝓝 0) := by
  have hi := tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ)
  have hc := (((hw.add_const 4).mul_const ((d-1 : ℕ) : ℝ)).add hi).mul hi
  have h := hc.add ((hi.pow 3).const_mul 3)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with S hS
  unfold Colour.budget
  push_cast
  field_simp
  ring

theorem cubic_room (d : ℕ) {T E : ℕ → ℕ} {r c w : ℝ} (hr : 0 < r) (hc : c < r)
    (ht : Tendsto (fun S => (T S : ℝ) / (S : ℝ)^3) atTop (𝓝 r))
    (he : Tendsto (fun S => (E S : ℝ) / (S : ℝ)^3) atTop (𝓝 c))
    (hw : Tendsto (fun S : ℕ => (flexRows S (T S) : ℝ) / S) atTop (𝓝 w)) :
    ∀ᶠ S : ℕ in atTop, mainTarget d S ≤ T S ∧
      E S + Colour.budget d S (2*S + lowerCuts S + flexRows S (T S)) + 3 ≤ T S := by
  have hm : Tendsto (fun S : ℕ => (mainTarget d S : ℝ) / (S : ℝ)^3) atTop (𝓝 0) := by
    refine (tendsto_natCast_atTop_atTop.const_div_atTop ((8*d-4 : ℕ) : ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with S hS
    rw [mainTarget, Nat.cast_mul, Nat.cast_pow]
    field_simp
  have hb := he.add (cubic_cost d hw)
  rw [add_zero] at hb
  filter_upwards [hm.eventually_lt ht hr, hb.eventually_lt ht hc,
    eventually_gt_atTop 0] with S hM hB hS
  have hs : 0 < (S : ℝ)^3 := by positivity
  rw [div_lt_div_iff_of_pos_right hs] at hM
  rw [← add_div, div_lt_div_iff_of_pos_right hs] at hB
  refine ⟨by exact_mod_cast hM.le, ?_⟩
  have hl : lowerCuts S ≤ S :=
    Nat.ceil_le.mpr (by linarith [Nat.cast_nonneg (α := ℝ) S])
  rw [Nat.add_assoc]
  refine le_trans ?_ (show E S + (Colour.budget d S (3*S + flexRows S (T S)) + 3) ≤ T S
    by exact_mod_cast hB.le)
  unfold Colour.budget
  gcongr
  omega

theorem cubic_target {r : ℝ} (hr : 0 < r) :
    Tendsto (fun S : ℕ => (⌈r * (S : ℝ)^3⌉₊ : ℝ) / (S : ℝ)^3) atTop (𝓝 r) := by
  have hup := ((tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ)).pow 3).const_add r
  rw [zero_pow (by decide : (3 : ℕ) ≠ 0), add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with S hS
    exact (le_div_iff₀ (by positivity : 0 < (S : ℝ)^3)).mpr (Nat.le_ceil _)
  filter_upwards [eventually_gt_atTop 0] with S hS
  have hs : 0 < (S : ℝ)^3 := by positivity
  rw [div_pow, one_pow, div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
  exact (Nat.ceil_lt_add_one (by positivity)).le

end Thresholds.App
