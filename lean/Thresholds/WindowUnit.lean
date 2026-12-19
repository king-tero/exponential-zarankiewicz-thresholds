import Thresholds.WindowDefs

/-! The unit scale and the larger of the two density cutoffs. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window

open Filter Real

variable {a s : ℕ} {N w d : ℝ}

theorem unit_bounds (ha : 2 ≤ a) (hN : 0 < N) (hd : 0 < d) (hdn : N*d^a = 1)
    (hdw : d ≤ w) (hw : w ≤ 1) :
    1 ≤ N*w^a ∧ 1 ≤ d*(N*w) ∧ w ≤ d*(N*w^a) ∧ 1 ≤ d*N := by
  have hmid : 1 ≤ d*(N*w) := calc
    1 = N*d^a := hdn.symm
    _ ≤ N*d^2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le (hdw.trans hw) ha) hN.le
    _ ≤ N*(d*w) := by rw [sq]; gcongr
    _ = d*(N*w) := mul_left_comm _ _ _
  refine ⟨hdn.ge.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hdw a) hN.le),
    hmid, ?_, hmid.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hN.le hw) hd.le)⟩
  have he : a - 1 + 1 = a := by omega
  calc
    w = N*(d^(a-1)*d)*w := by rw [← pow_succ, he, hdn, one_mul]
    _ ≤ N*(w^(a-1)*d)*w := by have := hd.trans_le hdw; gcongr
    _ = d*(N*w^a) := by rw [show w^a = w^(a-1)*w by rw [← pow_succ, he]]; ring

theorem weight {n t : ℕ} (hs : 1 ≤ s) (ha : s < a) (hn : 0 < n) (ht : t ≤ n) :
    ∃ d w : ℝ, 0 < d ∧ (n : ℝ)*d^a = 1 ∧ d ≤ w ∧ w ≤ 1 ∧ (t : ℝ) ≤ n*w^s ∧
      (n : ℝ)*w^a = max 1 (((t : ℝ)/(n : ℝ)^(1-(s : ℝ)/a))^((a : ℝ)/s)) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs' : 0 < (s : ℝ) := by positivity
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  let d := (1/(n : ℝ))^(1/(a : ℝ))
  let r := ((t : ℝ)/n)^(1/(s : ℝ))
  have hd : 0 < d := by unfold d; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hdn : (n : ℝ)*d^a = 1 := by
    unfold d
    rw [← rpow_mul_natCast (by positivity), one_div_mul_cancel ha'.ne', rpow_one,
      mul_div_cancel₀ _ hn'.ne']
  have ht' : (n : ℝ)*r^s = t := by
    unfold r
    rw [← rpow_mul_natCast (by positivity), one_div_mul_cancel hs'.ne', rpow_one,
      mul_div_cancel₀ _ hn'.ne']
  refine ⟨d, max d r, hd, hdn, le_max_left _ _, max_le ?_ ?_, ht'.ge.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (le_max_right d r) s) hn'.le), ?_⟩
  · exact rpow_le_one (by positivity) ((div_le_one hn').mpr (by exact_mod_cast hn)) (by positivity)
  · exact rpow_le_one (by positivity) ((div_le_one hn').mpr (by exact_mod_cast ht)) (by positivity)
  have hmax : (max d r)^a = max (d^a) (r^a) := by
    rcases le_total d r with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ hd.le h a)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hr h a)]
  rw [hmax, mul_max_of_nonneg _ _ hn'.le, hdn]
  congr 1
  unfold r
  rw [← rpow_mul_natCast (by positivity), one_div_mul_eq_div,
    div_rpow (Nat.cast_nonneg _) hn'.le, div_rpow (Nat.cast_nonneg _) (by positivity),
    ← rpow_mul hn'.le, show (1-(s : ℝ)/a)*(a/s) = (a : ℝ)/s - 1 by field_simp,
    rpow_sub hn', rpow_one]
  field_simp

theorem unit_small {ε : ℝ} (ha : 1 ≤ a) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, 0 < d → (n : ℝ)*d^a = 1 → d ≤ ε := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/ε^a))] with n hn
  intro d _ hdn
  have hn' : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  apply le_of_pow_le_pow_left₀ (by omega : a ≠ 0) he.le
  apply le_of_mul_le_mul_left _ hn'
  rw [hdn]
  exact (div_le_iff₀ (by positivity)).mp hn

end Thresholds.Window
