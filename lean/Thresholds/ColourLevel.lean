import Thresholds.ColourDefs

/-! Uniform estimates for the colouring threshold and the onset of the main construction. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Colour

open Real Filter

variable {d S a : ℕ}

theorem level_two (hS : 2 ≤ S) : level 2 S = ordinaryWidth S := by
  by_cases h : 32 ≤ S
  · have hw : extensionRows 2 S ≤ 4*S := ordinary_w_le h rfl
    rw [level, ite_eq_left ⟨h, hw⟩, ordinaryWidth, ite_eq_right (not_lt.mpr h)]
    rfl
  · rw [level, ite_eq_right (fun h' => h h'.1), ordinaryWidth, ite_eq_left (by omega)]

private theorem degree_one (T w : ℕ) : 1 ≤ (degreeProduct T w : ℝ) := by
  have h : 1 ≤ degreeProduct T w := by
    refine Finset.one_le_prod fun i hi => ?_
    exact le_trans (by decide : 1 ≤ 4) (terminalDegree_spec T (Finset.mem_Icc.mp hi).1).1
  exact_mod_cast h

theorem level_lower (hd : 2 ≤ d) (hS : 2 ≤ S) : 4^S ≤ level d S := by
  unfold level
  split
  · apply Nat.le_floor
    push_cast
    calc
      (4 : ℝ)^S = (4 : ℝ)^S * 1 * 1 * 1 * 1 := by simp
      _ ≤ (4 : ℝ)^S * (5/3)^lowerCuts S * 2^extensionRows d S * (3/2)^cubicRows S *
          degreeProduct (mainTarget d S) (extensionRows d S) := by
        gcongr
        · exact one_le_pow₀ (by norm_num)
        · exact one_le_pow₀ (by norm_num)
        · exact one_le_pow₀ (by norm_num)
        · exact degree_one _ _
      _ = highProduct d S := by
        rw [highProduct, pow_add, pow_add, pow_mul, show (5/3 : ℝ) = 2*(5/6) by norm_num, mul_pow]
        ring
  · exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega : 0 < d) |>.trans
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < S^2))) S

/-- At a = 4d - 2 the sided parameter estimate pays for the doubled first block. -/
private theorem main_parameters (hd : 2 ≤ d) (hS : 2 ≤ S) (ha : a = 4*d - 2) :
    3 * (extensionRows d S : ℝ) ≤ 80 * √a * √S ∧
    (extensionRows d S : ℝ) + 2 +
      logb 2 (degreeProduct (mainTarget d S) (extensionRows d S)) ≤ 80 * √a * √S := by
  have ht : 4 ≤ mainTarget d S := (show 4 ≤ 12*S^2 by nlinarith).trans (target_lower hd)
  have ht' : mainTarget d S = ⌈2 * (a : ℝ) * (S : ℝ)^2⌉₊ := by
    rw [show 2 * (a : ℝ) * (S : ℝ)^2 = (mainTarget d S : ℝ) by
      rw [mainTarget, show 8*d-4 = 2*a by omega]
      push_cast
      rfl, Nat.ceil_natCast]
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hu := sided_scale_parameters hS ha' ht'
  rw [sqrt_mul (by positivity)] at hu
  have hlog := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ mainTarget d S by exact_mod_cast (by omega : 2 ≤ mainTarget d S))
  rw [logb_self_eq_one (by norm_num)] at hlog
  have hw : (extensionRows d S : ℝ) =
      2 * (scaleU S (mainTarget d S) : ℝ) + scaleV (mainTarget d S) := by
    unfold extensionRows
    push_cast
    rfl
  have hv : scaleV (mainTarget d S) ≤ extensionRows d S := Nat.le_add_left _ _
  have hv' := Nat.cast_nonneg (α := ℝ) (scaleV (mainTarget d S))
  constructor <;> linarith only [hu, hw, hlog, hv', degree_log ht hv]

/-- An explicit sufficient cutoff for all uniformities. -/
theorem main_of_large (hd : 2 ≤ d) (h : 49 * (4*d - 2) ≤ S) :
    32 ≤ S ∧ extensionRows d S ≤ 4*S := by
  refine ⟨by omega, ?_⟩
  let a := 4*d - 2
  have hroot : 7 * √a ≤ √S := by
    apply le_sqrt_of_sq_le
    rw [mul_pow, sq_sqrt (by positivity)]
    exact_mod_cast h
  have hmul := mul_le_mul_of_nonneg_right hroot (sqrt_nonneg (S : ℝ))
  rw [← sq, sq_sqrt (by positivity)] at hmul
  have hw := (main_parameters hd (show 2 ≤ S by omega) (show a = 4*d - 2 by rfl)).1
  exact_mod_cast (show (extensionRows d S : ℝ) ≤ 4*S by linarith [Nat.cast_nonneg (α := ℝ) S])

theorem eventually_main (hd : 2 ≤ d) :
    ∀ᶠ S : ℕ in atTop, 32 ≤ S ∧ extensionRows d S ≤ 4*S :=
  eventually_atTop.mpr ⟨49 * (4*d - 2), fun _ h => main_of_large hd h⟩

private theorem high_bound (hd : 2 ≤ d) (hS : 2 ≤ S) (ha : a = 4*d - 2) :
    highProduct d S ≤ graphScaleBase ^ S * 2 ^ (80 * √a * √S) := by
  have hbase : 0 < graphScaleBase := by linarith [graphScaleBase_ge_four]
  have hprod := zero_lt_one.trans_le (degree_one (mainTarget d S) (extensionRows d S))
  have hround := ordinary_rounding (S := S) (P := lowerCuts S) (R := cubicRows S)
    (w := extensionRows d S) rfl rfl rfl
  unfold highProduct
  apply (logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mp
  rw [logb_mul (by positivity) hprod.ne', logb_mul (pow_pos hbase S).ne' (by positivity),
    logb_pow 2 graphScaleBase, logb_rpow (by norm_num) (by norm_num)]
  linarith only [hround, (main_parameters hd hS ha).2]

private theorem fallback_bound {N : ℕ} (hd : 2 ≤ d) (hS : 2 ≤ S) (hN : S ≤ N) :
    (((4*d*S^2)^S : ℕ) : ℝ) ≤ graphScaleBase ^ S *
      2 ^ (√N * logb 2 ((d : ℝ)*N^2) * √S) := by
  have hbase : 0 < graphScaleBase := by linarith [graphScaleBase_ge_four]
  have h : (S : ℝ) ≤ N := by exact_mod_cast hN
  have hr : (S : ℝ) ≤ √N * √S := by
    simpa only [← sq, sq_sqrt (Nat.cast_nonneg S)] using
      mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) (sqrt_nonneg (S : ℝ))
  have hp : 1 ≤ (d : ℝ)*N^2 := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (by omega : 1 ≤ d)) (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N)))
  have hl := logb_nonneg (by norm_num : (1 : ℝ) < 2) hp
  push_cast
  calc
    _ ≤ graphScaleBase ^ S * ((d : ℝ)*N^2)^S := by
      rw [← mul_pow, mul_assoc]
      gcongr
      exact graphScaleBase_ge_four
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
        (pow_pos (zero_lt_one.trans_le hp) S)).mp
      rw [logb_pow]
      linarith only [mul_le_mul_of_nonneg_right hr hl]

theorem level_upper (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ (d = 2 → C = 84) ∧ ∀ S : ℕ, 2 ≤ S →
      (level d S : ℝ) ≤ graphScaleBase ^ S * 2 ^ (C * √S) := by
  by_cases h : d = 2
  · subst d
    refine ⟨84, by norm_num, fun _ => rfl, fun S hS => ?_⟩
    rw [level_two hS]
    exact ordinary_width_bound hS
  let a := 4*d - 2
  let N := 49 * a
  have ha : 0 < a := by unfold a; omega
  have hbase : 0 < graphScaleBase := by linarith [graphScaleBase_ge_four]
  refine ⟨max (80 * √a) (√N * logb 2 ((d : ℝ)*N^2)),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), fun he => (h he).elim, ?_⟩
  intro S hS
  unfold level
  split
  · refine (Nat.floor_le (by unfold highProduct; positivity)).trans
      ((high_bound hd hS (show a = 4*d - 2 by rfl)).trans ?_)
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))) (by positivity)
  · rename_i hsmall
    have hn : S ≤ N := le_of_not_ge (fun hge => hsmall (main_of_large hd hge))
    refine (fallback_bound hd hS hn).trans ?_
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))) (by positivity)

end Thresholds.Colour
