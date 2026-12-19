import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Field

/-! A falling-factorial moment estimate preserving the leading constant. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi

open Real

variable {s b : ℕ} {z : ℝ}

/-- Weighted AM-GM between the s-th power and one, also for b = 0. -/
private theorem interpolate (hs : 0 < s) (hb : b ≤ s) {x : ℝ} (hx : 0 ≤ x) :
    x^b ≤ (b : ℝ)/s * x^s + (1 - (b : ℝ)/s) := by
  have hs' : (0 : ℝ) < s := by positivity
  have hc : 0 ≤ 1 - (b : ℝ)/s :=
    sub_nonneg.mpr ((div_le_one hs').mpr (Nat.cast_le.mpr hb))
  have h := geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ (b : ℝ)/s) hc
    (pow_nonneg hx s) zero_le_one (by ring)
  rw [← rpow_natCast_mul hx, mul_div_cancel₀ _ hs'.ne', rpow_natCast,
    one_rpow, mul_one, mul_one] at h
  exact h

/-- Convexity accounts for the shift by s before transferring the order. -/
private theorem normalize (hs : 0 < s) (hb : b ≤ s) (hz : 0 < z) (m : ℕ) :
    (m.descFactorial b : ℝ) / (z+s)^b ≤
      z/(z+s) * ((b : ℝ)/s) * ((m.descFactorial s : ℝ) / z^s) +
        (1 - z/(z+s) * ((b : ℝ)/s)) := by
  let x := ((m+1-s : ℕ) : ℝ) / z
  have hx : 0 ≤ x := by unfold x; positivity
  have hw : z/(z+s) + (s : ℝ)/(z+s) = 1 := by rw [← add_div, div_self (by positivity)]
  have hbase : (m : ℝ)/(z+s) ≤ z/(z+s)*x + (s : ℝ)/(z+s) := by
    unfold x
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hz.ne', ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show m ≤ (m+1-s)+s by omega))
      (by positivity)
  have hconv := (convexOn_pow (𝕜 := ℝ) b).2 (Set.mem_Ici.mpr hx)
    (Set.mem_Ici.mpr zero_le_one) (by positivity) (by positivity) hw
  simp only [smul_eq_mul, mul_one, one_pow] at hconv
  have hhigh : x^s ≤ (m.descFactorial s : ℝ) / z^s := by
    unfold x
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.pow_sub_le_descFactorial m s)
      (by positivity)
  calc
    _ ≤ ((m : ℝ)/(z+s))^b := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow m b)
        (by positivity)
    _ ≤ (z/(z+s)*x + (s : ℝ)/(z+s))^b := pow_le_pow_left₀ (by positivity) hbase b
    _ ≤ z/(z+s)*x^b + (s : ℝ)/(z+s) := hconv
    _ ≤ z/(z+s)*((b : ℝ)/s*((m.descFactorial s : ℝ)/z^s) + (1-(b : ℝ)/s)) +
        (s : ℝ)/(z+s) := by
      gcongr
      exact (interpolate hs hb hx).trans
        (add_le_add (mul_le_mul_of_nonneg_left hhigh (by positivity)) le_rfl)
    _ = _ := by linarith only [hw]

theorem sharp_moment {X : Type*} [Fintype X] {s b N : ℕ} {z : ℝ}
    (hs : 0 < s) (hb : b ≤ s) (hz : 0 < z) (hcard : Fintype.card X ≤ N)
    (f : X → ℕ) (hf : ((∑ x, (f x).descFactorial s : ℕ) : ℝ) ≤ (N : ℝ)*z^s) :
    ((∑ x, (f x).descFactorial b : ℕ) : ℝ) ≤ (N : ℝ)*(z+(s : ℝ))^b := by
  let θ := z/(z+s) * ((b : ℝ)/s)
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hθ' : 0 ≤ 1 - θ := by
    apply sub_nonneg.mpr
    have hb' : (b : ℝ)/s ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hb)
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ z/(z+s)) hb').trans
      ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  rw [← div_le_iff₀ (pow_pos hz s), Nat.cast_sum, Finset.sum_div] at hf
  rw [← div_le_iff₀ (by positivity : 0 < (z+s)^b), Nat.cast_sum, Finset.sum_div]
  refine (Finset.sum_le_sum (s := Finset.univ) fun x _ => normalize hs hb hz (f x)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hf hθ)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hθ')).trans_eq ?_
  ring

end Thresholds.Multi
