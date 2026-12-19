import Thresholds.WindowDefs

/-! Truncation of a falling-factorial moment using a higher moment. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window

private theorem below {b m j : ℕ} {T : ℝ} (hb : 1 ≤ b) (hj : j ≤ m) (hm : (m : ℝ) ≤ T) :
    (m.descFactorial b : ℝ) ≤
      (j.descFactorial b : ℝ) + (b : ℝ) * T^(b-1) * ((m : ℝ) - j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  rw [Nat.succ_sub_one]
  induction m, hj using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have hle := ((Nat.cast_le (α := ℝ)).mpr m.le_succ).trans hm
    have he : (m+1).descFactorial (k+1) =
        m.descFactorial (k+1) + (k+1) * m.descFactorial k := by
      rw [Nat.succ_descFactorial_succ]
      linarith only [Nat.descFactorial_mul_self m k]
    have hk : (m.descFactorial k : ℝ) ≤ T^k :=
      (by exact_mod_cast Nat.descFactorial_le_pow m k : (m.descFactorial k : ℝ) ≤ (m : ℝ)^k).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hle k)
    rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_succ m]
    linarith only [ih hle, mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (k+1) : (0 : ℝ) ≤ _)]

/-- Below the cutoff each new point costs at most b T^(b-1).
Above it, the final s-b factors are all at least T/2. -/
theorem truncate {b s : ℕ} {T : ℝ} (hb : 1 ≤ b) (hs : b < s) (hT : 2 * (s : ℝ) ≤ T)
    {m j : ℕ} (hj : j ≤ m) :
    (m.descFactorial b : ℝ) ≤ (j.descFactorial b : ℝ) + (b : ℝ) * T^(b-1) * ((m : ℝ)-j) +
      (2/T)^(s-b) * (m.descFactorial s : ℝ) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hT0 := lt_of_lt_of_le (by positivity) hT
  rcases le_or_gt (m : ℝ) T with hm | hm
  · exact (below hb hj hm).trans (le_add_of_nonneg_right (by positivity))
  have hd : (0 : ℝ) ≤ (m : ℝ) - j := sub_nonneg.mpr (Nat.cast_le.mpr hj)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have hsm : s ≤ m := by exact_mod_cast (by linarith : (s : ℝ) ≤ m)
  have hc : T/2 ≤ ((m-b+1-(s-b) : ℕ) : ℝ) := by
    rw [show m-b+1-(s-b) = m+1-s by omega, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith
  have hf : (T/2)^(s-b) ≤ ((m-b).descFactorial (s-b) : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hc _).trans
      (by exact_mod_cast Nat.pow_sub_le_descFactorial (m-b) (s-b))
  rw [← Nat.descFactorial_mul_descFactorial hs.le, Nat.cast_mul, ← mul_assoc]
  apply le_mul_of_one_le_left (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by positivity))
  rw [← mul_pow, show 2/T * (T/2) = 1 by field_simp, one_pow]

theorem truncated_sum {X : Type*} [Fintype X] {b s : ℕ} {R Z N δ : ℝ}
    (hb : 1 ≤ b) (hs : b < s) (hR : 2 * (s : ℝ) ≤ R) (hZ : 1 ≤ Z)
    {m j : X → ℕ} (hj : ∀ x, j x ≤ m x) (hd : ∑ x, ((m x : ℝ)-j x) ≤ δ*Z*N)
    (ht : ∑ x, ((m x).descFactorial s : ℝ) ≤ Z^s*N) :
    ∑ x, ((m x).descFactorial b : ℝ) ≤ ∑ x, ((j x).descFactorial b : ℝ) +
      ((b : ℝ)*R^(b-1)*δ + (2/R)^(s-b))*Z^b*N := by
  have hR0 := le_trans (by positivity) hR
  have hZ0 := zero_lt_one.trans_le hZ
  have hT := hR.trans (le_mul_of_one_le_right hR0 hZ)
  refine (Finset.sum_le_sum (s := Finset.univ) fun x _ => truncate hb hs hT (hj x)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by positivity)))
    (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq ?_
  rw [mul_pow, ← div_div, div_pow, pow_sub₀ Z hZ0.ne' hb, pow_sub₀ Z hZ0.ne' hs.le]
  field_simp
  ring

end Thresholds.Window
