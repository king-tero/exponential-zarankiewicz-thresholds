import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field

/-! Lower degree moments and the exponent in the clique recurrence. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Real

/-- Normalize by the natural degree scale, then bound each lower power by
one plus the s-th power. -/
theorem lower_moment {s : ℕ} (hs : 1 ≤ s) {α C : ℝ} (ha : 0 ≤ α) (ha' : α ≤ s)
    (hC : 0 < C) {X : Type} [Fintype X] (D : X → ℕ)
    (h : (∑ x : X, (D x : ℝ)^s) ≤ C * (Fintype.card X : ℝ)^s) :
    (∑ x : X, (D x : ℝ)^α) ≤ (1+C) * (Fintype.card X : ℝ)^(1+α*(1-1/(s : ℝ))) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Fintype.sum_empty]
    positivity
  let n := (Fintype.card X : ℝ)
  let z := n^(1-1/(s : ℝ))
  have hn : 0 < n := by unfold n; exact_mod_cast (Fintype.card_pos (α := X))
  have hz : 0 < z := rpow_pos_of_pos hn _
  have hs' : (s : ℝ) ≠ 0 := by positivity
  have hzpow : n * z^s = n^s := by
    unfold z
    rw [← rpow_mul_natCast hn.le, sub_mul, one_mul, one_div_mul_cancel hs',
      ← rpow_natCast n s, rpow_sub hn, rpow_one, mul_div_cancel₀ _ hn.ne']
  have hnorm : ∑ x : X, ((D x : ℝ) / z)^s ≤ C * n := by
    simp only [div_pow, ← Finset.sum_div]
    rw [div_le_iff₀ (pow_pos hz _), mul_assoc, hzpow]
    exact h
  have hsum : ∑ x : X, ((D x : ℝ) / z)^α ≤ (1+C) * n := by
    calc
      _ ≤ ∑ x : X, (1 + ((D x : ℝ) / z)^s) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rcases le_total ((D x : ℝ)/z) 1 with hx | hx
        · exact (rpow_le_one (by positivity) hx ha).trans (le_add_of_nonneg_right (by positivity))
        · rw [← rpow_natCast _ s]
          exact (rpow_le_rpow_of_exponent_le hx ha').trans (le_add_of_nonneg_left zero_le_one)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, add_mul, one_mul]
        exact add_le_add le_rfl hnorm
  simp only [div_rpow (Nat.cast_nonneg _) hz.le, ← Finset.sum_div] at hsum
  rw [rpow_add hn, rpow_one, mul_comm α, rpow_mul hn.le, ← mul_assoc]
  exact (div_le_iff₀ (rpow_pos_of_pos hz _)).mp hsum

noncomputable def cliqueExponent (m s : ℕ) : ℝ :=
  (m : ℝ) - (m.choose 2 : ℝ) / s

theorem exponent_step {s m : ℕ} (hs : 1 ≤ s) (hm : 2 ≤ m) (hms : m ≤ s+1) :
    0 ≤ cliqueExponent m s ∧ cliqueExponent m s ≤ (s+1 : ℝ) ∧
    1 + cliqueExponent m s * (1-1/((s+1 : ℕ) : ℝ)) = cliqueExponent (m+1) (s+1) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hms' : (m : ℝ) ≤ (s : ℝ)+1 := by exact_mod_cast hms
  unfold cliqueExponent
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hs').mpr ?_),
    (sub_le_self _ (by positivity)).trans hms', ?_⟩
  · have h : m.choose 2 ≤ m*(m-1) := Nat.choose_two_right m ▸ Nat.div_le_self _ _
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m))
  · rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    field_simp
    ring

end Thresholds.App
