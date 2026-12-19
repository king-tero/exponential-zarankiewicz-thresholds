import Thresholds.ColourTheorem

/-! The number of prescribed edges covered by the two probability bounds. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.App

open Real Filter Topology

def edgeBudget (d S : ℕ) : ℕ :=
  if 32 ≤ S ∧ extensionRows d S ≤ 4*S then
    mainTarget d S - Colour.budget d S (2*S + lowerCuts S + extensionRows d S) - 3
  else 4*d*S^2 - Colour.budget d S S - 2

variable {d S : ℕ}

private theorem main_room (hd : 2 ≤ d) (hS : 32 ≤ S) (hw : extensionRows d S ≤ 4*S) :
    4*S^2 + (Colour.budget d S (2*S + lowerCuts S + extensionRows d S) + 3) ≤
      mainTarget d S := by
  have hs : (32 : ℝ) ≤ S := by exact_mod_cast hS
  have hp : (lowerCuts S : ℝ) < (S : ℝ)/16 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hp' : 10*lowerCuts S ≤ S := by
    exact_mod_cast (show 10*(lowerCuts S : ℝ) ≤ S by linarith)
  have hb : 10*(2*S + lowerCuts S + extensionRows d S) ≤ 61*S := by omega
  have hb' := Nat.mul_le_mul_right S (Nat.mul_le_mul_right (d-1) hb)
  have hs' : 10*(S+3) ≤ 9*S^2 := by nlinarith
  have hd' := Nat.le_mul_of_pos_left (S^2) (show 0 < d-1 by omega)
  rw [mainTarget, show 8*d - 4 = 8*(d-1) + 4 by omega, Colour.budget]
  linarith only [hb', hs', hd']

theorem budget_lower (hd : 2 ≤ d) (hS : 2 ≤ S) : 4*S^2 ≤ edgeBudget d S := by
  unfold edgeBudget
  split
  · rename_i h
    rw [Nat.sub_sub]
    exact Nat.le_sub_of_add_le (main_room hd h.1 h.2)
  · rw [Nat.sub_sub]
    apply Nat.le_sub_of_add_le
    have hd' := Nat.le_mul_of_pos_left (S^2) (show 0 < d-1 by omega)
    rw [show 4*d = 4*(d-1) + 4 by omega, Colour.budget]
    nlinarith

/-- Only the rounded lower cuts contribute a nonzero limiting fraction of extra rows. -/
private theorem rows_limit (d : ℕ) :
    Tendsto (fun S : ℕ => ((2*S + lowerCuts S + extensionRows d S : ℕ) : ℝ)/S)
      atTop (𝓝 (33/16)) := by
  let A := ((8*d - 4 : ℕ) : ℝ)
  let C := 2*√(6*A) + √(√(24*A)) + 4
  have hup := (Clean.clean_decay C).const_add (33/16)
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with S hS
    have hp : (S : ℝ)/16 ≤ lowerCuts S := Nat.le_ceil _
    apply (le_div_iff₀ (by positivity : 0 < (S : ℝ))).mpr
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (extensionRows d S)]
  filter_upwards [eventually_ge_atTop 1] with S hS
  have hs : 0 < (S : ℝ) := by positivity
  have ht : (mainTarget d S : ℝ) = A * (S : ℝ)^2 := by
    rw [mainTarget, Nat.cast_mul, Nat.cast_pow]
  have hu : (scaleU S (mainTarget d S) : ℝ) ≤ √(6*A)*√S + 1 := by
    unfold scaleU
    refine (Nat.ceil_lt_add_one (sqrt_nonneg _)).le.trans ?_
    rw [ht, show 6 * (A * (S : ℝ)^2) / S = 6*A*S by field_simp, sqrt_mul (by positivity)]
  have hv : (scaleV (mainTarget d S) : ℝ) ≤ √(√(24*A))*√S + 1 := by
    unfold scaleV
    refine (Nat.ceil_lt_add_one (sqrt_nonneg _)).le.trans ?_
    rw [ht, ← mul_assoc, sqrt_mul (by positivity), sqrt_sq hs.le, sqrt_mul (by positivity)]
  have hp : (lowerCuts S : ℝ) < (S : ℝ)/16 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr : 1 ≤ √(S : ℝ) := one_le_sqrt.mpr (by exact_mod_cast hS)
  apply (div_le_iff₀ hs).mpr
  rw [add_mul, div_mul_eq_mul_div C, mul_div_assoc C, div_sqrt, extensionRows]
  push_cast
  unfold C
  linarith only [hu, hv, hp, hr]

theorem budget_limit (hd : 2 ≤ d) :
    Tendsto (fun S : ℕ => (edgeBudget d S : ℝ)/(S : ℝ)^2) atTop
      (𝓝 ((8*(d : ℝ)-4) - (49/16)*((d : ℝ)-1))) := by
  have hi := tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ)
  have hb := ((((rows_limit d).add_const 1).mul_const ((d : ℝ)-1)).add hi).const_sub
    (8*(d : ℝ)-4)
  have h := hb.sub ((hi.pow 2).const_mul 3)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Colour.eventually_main hd] with S hS
  have hs : (S : ℝ) ≠ 0 := by have := hS.1; positivity
  have hroom := (Nat.le_add_left _ _).trans (main_room hd hS.1 hS.2)
  rw [edgeBudget, ite_eq_left hS, Nat.sub_sub, Nat.cast_sub hroom, mainTarget, Colour.budget]
  push_cast [Nat.cast_sub (show 4 ≤ 8*d by omega), Nat.cast_sub (show 1 ≤ d by omega)]
  field_simp
  ring

theorem budget_eventually (hd : 2 ≤ d) {c : ℝ}
    (hc : c < (8*(d : ℝ)-4) - (49/16)*((d : ℝ)-1)) :
    ∀ᶠ S : ℕ in atTop, c*(S : ℝ)^2 ≤ (edgeBudget d S : ℝ) := by
  filter_upwards [(budget_limit hd).eventually (le_mem_nhds hc),
    eventually_ge_atTop 1] with S h hS
  exact (le_div_iff₀ (by positivity : 0 < (S : ℝ)^2)).mp h

end Thresholds.App
