import Thresholds.Choices

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Colour

open Thresholds.Clean Thresholds.Geo

/-- Fix a vertex draw outside B before sampling the colouring. -/
theorem good_slice {A G : Type*} [Finite A] [Nonempty A] [Finite G] [Nonempty G]
    {B : Set A} {D : Set (A × G)} {r : ℝ} (hr : 0 < r)
    (hb : prob B < 1/2) (hd : prob D ≤ r) :
    ∃ a, a ∉ B ∧ prob {g | (a, g) ∈ D} ≤ 2*r := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite G
  let f (a : A) := prob {g | (a, g) ∈ D}
  have hA : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos (α := A)
  rw [prob_slice (Equiv.prodComm G A), div_le_iff₀ hA] at hd
  change ∑ a, f a ≤ r * (Nat.card A : ℝ) at hd
  rw [prob, div_lt_iff₀ hA] at hb
  by_contra! h
  have hpoint (a : A) : 2*r ≤ f a + 2*r * mark B a := by
    by_cases ha : a ∈ B
    · rw [mark, ite_eq_left ha, mul_one]
      exact le_add_of_nonneg_left (prob_nonneg _)
    · rw [mark, ite_eq_right ha, mul_zero, add_zero]
      exact (h a ha).le
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpoint a)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_mark] at hsum
  linarith only [hsum, hd, mul_lt_mul_of_pos_left hb hr]

theorem few_bad {q : ℕ} (hq : 6400 ≤ q) :
    36 / Real.sqrt (q : ℝ) + 1/(q : ℝ) < 1/2 := by
  have h : (6400 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : 80 ≤ Real.sqrt (q : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  calc
    _ ≤ (36 : ℝ) / 80 + 1/6400 :=
      add_le_add (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h)
    _ < _ := by norm_num

theorem twice_small {q S : ℕ} (hq : 2 ≤ q) :
    2 * (q : ℝ) ^ (-((S : ℝ)^2) - 2) < 1 := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  calc
    _ ≤ 2 * (q : ℝ) ^ (-(2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [sq_nonneg (S : ℝ)])
    _ < _ := by
      rw [Real.rpow_neg hq0.le, Real.rpow_two, ← div_eq_mul_inv,
        div_lt_iff₀ (by positivity : 0 < (q : ℝ) ^ 2)]
      nlinarith

end Thresholds.Colour
