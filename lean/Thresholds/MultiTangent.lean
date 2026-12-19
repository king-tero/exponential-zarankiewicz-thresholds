import Thresholds.MultiSparseMoment

/-! A discrete tangent inequality for pairs of falling factorials. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi

private noncomputable def slope (b j : ℕ) : ℝ :=
  (b : ℝ) * j.descFactorial (b-1)

private theorem increment {b : ℕ} (hb : 0 < b) (j : ℕ) :
    ((j+1).descFactorial b : ℝ) = (j.descFactorial b : ℝ) + slope b j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [slope, Nat.succ_sub_one, Nat.succ_descFactorial_succ]
  exact_mod_cast (show (j+1) * j.descFactorial n =
      j.descFactorial (n+1) + (n+1) * j.descFactorial n by
    linarith only [Nat.descFactorial_mul_self j n])

/-- Cross multiplication keeps the comparison valid at zero increments. -/
private theorem slope_order {b s i j : ℕ} (hbs : b ≤ s) (hij : i ≤ j) :
    slope s i * slope b j ≤ slope b i * slope s j := by
  have h := Nat.descFactorial_le ((s-1)-(b-1)) (Nat.sub_le_sub_right hij (b-1))
  have hmul := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr h)
    (show 0 ≤ (s : ℝ) * b * i.descFactorial (b-1) * j.descFactorial (b-1) by positivity)
  have hbs' := Nat.sub_le_sub_right hbs 1
  unfold slope
  rw [← Nat.descFactorial_mul_descFactorial (n := i) hbs',
    ← Nat.descFactorial_mul_descFactorial (n := j) hbs', Nat.cast_mul, Nat.cast_mul]
  linarith only [hmul]

private theorem tangent_at {s b : ℕ} (hb : 0 < b) (hbs : b ≤ s) (k m : ℕ) :
    ((m.descFactorial b : ℝ) - k.descFactorial b) * slope s k ≤
    ((m.descFactorial s : ℝ) - k.descFactorial s) * slope b k := by
  have hs := hb.trans_le hbs
  rcases le_total m k with hm | hm
  · induction hm using Nat.decreasingInduction with
    | self => simp
    | of_succ j hj ih =>
      rw [increment hb, increment hs] at ih
      linarith only [ih, slope_order hbs (show j ≤ k by omega)]
  · induction m, hm using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [increment hb, increment hs]
      linarith only [ih, slope_order hbs hj]

/-- At a nonzero s-th increment, the line through consecutive orders k and
k+1 majorizes the b-th falling factorial at every integer m. -/
theorem tangent {s b k : ℕ} (hb : 0 < b) (hbs : b ≤ s) (hk : s-1 ≤ k) (m : ℕ) :
    ((m.descFactorial b : ℝ) - k.descFactorial b) * ((s : ℝ) * k.descFactorial (s-1)) ≤
    ((m.descFactorial s : ℝ) - k.descFactorial s) * ((b : ℝ) * k.descFactorial (b-1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact tangent_at hb hbs (s-1+j) m

end Thresholds.Multi
