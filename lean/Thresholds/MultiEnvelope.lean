import Thresholds.MultiTangent

/-! An affine bound for one falling-factorial moment in terms of another. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Multi

def slope (s b k : ℕ) : ℝ :=
  ((b : ℝ) * k.descFactorial (b-1)) / ((s : ℝ) * k.descFactorial (s-1))

def intercept (s b k : ℕ) : ℝ :=
  (k.descFactorial b : ℝ) - slope s b k * (k.descFactorial s : ℝ)

variable {s b k : ℕ}

private theorem denominator_pos (hs : 0 < s) (hk : s-1 ≤ k) :
    0 < (s : ℝ) * k.descFactorial (s-1) :=
  mul_pos (Nat.cast_pos.mpr hs) (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk))

theorem slope_bounds (hb : 0 < b) (hbs : b < s) (hk : s-1 ≤ k) :
    0 ≤ slope s b k ∧ slope s b k ≤ 1 := by
  unfold slope
  refine ⟨by positivity, (div_le_one (denominator_pos (hb.trans hbs) hk)).mpr ?_⟩
  have he : k.descFactorial (b-1) ≤ k.descFactorial (s-1) := by
    rw [← Nat.descFactorial_mul_descFactorial (Nat.sub_le_sub_right hbs.le 1)]
    exact Nat.le_mul_of_pos_left _ (Nat.descFactorial_pos.mpr (Nat.sub_le_sub_right hk _))
  exact_mod_cast Nat.mul_le_mul hbs.le he

private theorem line_bound (hb : 0 < b) (hbs : b < s) (hk : s-1 ≤ k) (m : ℕ) :
    (m.descFactorial b : ℝ) ≤ intercept s b k + slope s b k * m.descFactorial s := by
  have h := (le_div_iff₀ (denominator_pos (hb.trans hbs) hk)).mpr (tangent hb hbs.le hk m)
  rw [mul_div_assoc] at h
  refine (sub_le_iff_le_add.mp h).trans_eq ?_
  unfold intercept slope
  ring

theorem intercept_ge (hb : 0 < b) (hbs : b < s) (hk : s-1 ≤ k) :
    ((s-1).descFactorial b : ℝ) ≤ intercept s b k := by
  have hz : (s-1).descFactorial s = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  simpa only [hz, Nat.cast_zero, mul_zero, add_zero] using line_bound hb hbs hk (s-1)

theorem envelope {X : Type} [Fintype X] {s b k N : ℕ} (hb : 0 < b) (hbs : b < s)
    (hk : s-1 ≤ k) (hN : Fintype.card X ≤ N) (f : X → ℕ) :
    ((∑ x, (f x).descFactorial b : ℕ) : ℝ) ≤
      intercept s b k * N + slope s b k * ((∑ x, (f x).descFactorial s : ℕ) : ℝ) := by
  rw [Nat.cast_sum, Nat.cast_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) fun x _ => line_bound hb hbs hk (f x)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
    ← Finset.mul_sum]
  have hi := (Nat.cast_nonneg _).trans (intercept_ge hb hbs hk)
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN) hi) le_rfl

end Thresholds.Multi
