import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Factorial.Basic

/-! The power-mean step of the Kővári–Sós–Turán bound. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Sided

open Real

theorem kst_mean {n m s t : ℕ} (D : Fin n → ℕ) (hs : 1 ≤ s)
    (h : ∑ j, (D j).descFactorial s ≤ (t-1)*m^s) :
    ((∑ j, D j : ℕ) : ℝ) ≤ ((t-1 : ℕ) : ℝ)^(1/(s : ℝ)) * m * (n : ℝ)^(1-1/(s : ℝ)) +
      ((s-1 : ℕ) : ℝ) * n := by
  let F (j : Fin n) := D j + 1 - s
  have hsum : ∑ j, D j ≤ (∑ j, F j) + (s-1)*n := by
    calc
      _ ≤ ∑ j, (F j + (s-1)) := Finset.sum_le_sum fun j _ => by unfold F; omega
      _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
  have hf : ∑ j, (F j : ℝ)^s ≤ ((t-1 : ℕ) : ℝ) * (m : ℝ)^s := by
    have hpow : ∑ j, (F j)^s ≤ (t-1)*m^s :=
      (Finset.sum_le_sum fun j _ => Nat.pow_sub_le_descFactorial (D j) s).trans h
    exact_mod_cast hpow
  have hmean := rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
    (f := fun j => (F j : ℝ)) (show (1 : ℝ) ≤ s by exact_mod_cast hs) (fun _ _ => by positivity)
  simp only [rpow_natCast, Finset.card_univ, Fintype.card_fin] at hmean
  have hs₀ : (s : ℝ) ≠ 0 := by positivity
  refine (Nat.cast_le.mpr hsum).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
  refine add_le_add ?_ le_rfl
  refine (pow_le_pow_iff_left₀ ?_ ?_ (show s ≠ 0 by omega)).mp ?_
  · exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  · positivity
  rw [mul_pow, mul_pow, ← rpow_mul_natCast (by positivity), ← rpow_mul_natCast (by positivity),
    sub_mul, one_mul, one_div_mul_cancel hs₀, rpow_one, mul_comm (_ * _)]
  exact hmean.trans (mul_le_mul_of_nonneg_left hf (by positivity))

end Thresholds.Sided
