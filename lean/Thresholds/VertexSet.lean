import Thresholds.Expected
import Thresholds.CleanCircuit
import Thresholds.CleanMoment
import Thresholds.Bounds

/-! A finite uniform version of Lemma 10 and its shorter-list variant. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Clean
open Module Real

variable {K : Type*} [Field K] [Fintype K]
variable {L B P D S J w d : ℕ}
variable {H C : Functions K (Point K L B)} {G : Fin D → Functions K (Point K L B)}

private theorem mean_identity (K : Type*) [Field K] [Fintype K]
    (hB : L + B = S + P + D) :
    (Fintype.card K : ℝ)^S = (Fintype.card (Point K L B) : ℝ) *
      (Fintype.card K : ℝ) ^ (-(P + (D : ℝ))) := by
  have hq : (0 : ℝ) < Fintype.card K := by positivity
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, ← pow_add, hB, Nat.cast_pow, ← rpow_natCast, ← rpow_natCast,
    ← rpow_add hq]
  congr 1
  push_cast
  ring

theorem vertex_moments (h : Spaces H C) (hG : ∀ i, H ≤ G i)
    (hB : L + B = S + P + D) [Fintype (outcome P C G)] :
    avg (count (points P C G)) = (Fintype.card K : ℝ)^S ∧
      avg (fun ω => (count (points P C G) ω - (Fintype.card K : ℝ)^S)^2) ≤
        (Fintype.card K : ℝ)^S := by
  refine moments _ _ _ (mean_identity K hB) (by positivity) ?_
  intro n hn t ht
  rw [tuple_exact P hG t (rows_three h n (by omega) t ht) (rows_two h n hn t ht),
    neg_mul_eq_neg_mul, Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ Fintype.card K)]

private theorem failure_scale {q : ℝ} (hq : 1 ≤ q) (hS : 2 ≤ S) :
    (√q)^2 / q^S + 35 / √q ≤ 36 / √q := by
  have hp : 0 < q := by linarith
  have hq2 := pow_le_pow_right₀ hq hS
  have hs : √q ≤ q := (Real.sqrt_le_left hp.le).mpr (by nlinarith)
  rw [sq_sqrt hp.le, show 36 / √q = 1 / √q + 35 / √q by ring]
  apply add_le_add_left
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_left hs hp.le).trans (by simpa [pow_two] using hq2)

/-- An explicit exceptional probability, uniform in all parameters.
The retained size differs from q^S by at most 2 q^S / √q. -/
theorem independent_vertices (h : Spaces H C) (hG : ∀ i, H ≤ G i)
    (hP : P = lowerCuts J) (hD : D = S + w) (hL : L = cubicRows J + w)
    (hB : L + B = S + P + D) (hS : 32 ≤ S) (hJ : J ≤ S)
    (hw : 21 * Real.sqrt S ≤ w) (hq : 2 * S < Fintype.card K) :
    prob ((cleanEvent H J ((Fintype.card K : ℝ)^S) (√(Fintype.card K)) (points P C G))ᶜ)
      ≤ 36 / √(Fintype.card K) := by
  let : Fintype (outcome P C G) := Fintype.ofFinite _
  let q := (Fintype.card K : ℝ)
  have hq₁ : 1 ≤ q := by unfold q; exact_mod_cast (Fintype.card_pos (α := K))
  have hq₀ : 0 < q := by linarith
  refine le_trans (clean_tail _ H J (q^S) (√q) (by positivity) (by positivity)
    (vertex_moments h hG hB).2 ?_ ?_) (failure_scale hq₁ (by omega : 2 ≤ S))
  · apply (expected_circuits h hG hP hD hL hB hS hJ hw hq).trans
    have hx : q ^ (-(113 / 100 : ℝ)) ≤ q ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq₁ (by norm_num)
    have hy := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
      (by norm_num : (0 : ℝ) ≤ 35)) (by positivity : 0 ≤ q^S)
    rw [rpow_neg_one] at hy
    rw [sq_sqrt hq₀.le]
    exact hy.trans_eq (by ring)
  · intro ω
    exact delete_circuits H J (rows_three h) (points P C G ω)

end Thresholds.Clean
end

