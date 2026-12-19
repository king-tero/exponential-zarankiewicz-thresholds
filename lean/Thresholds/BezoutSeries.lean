import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Generating series for the dimensions of filtered coordinate rings. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Bezout

def series (f : ℕ → ℕ) (x : ℝ) : ℝ := ∑' t, (f t : ℝ) * x ^ t

def bounded (f : ℕ → ℕ) : Prop := ∃ n : ℕ, ∀ t, f t ≤ (t + n).choose n

variable {f g h : ℕ → ℕ} {x : ℝ} {d n : ℕ}

theorem series_nonneg (f : ℕ → ℕ) (hx : 0 < x) : 0 ≤ series f x :=
  tsum_nonneg fun t => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.le t)

private theorem term_le {a b : ℕ} (hx : 0 < x) (t : ℕ) (h : a ≤ b) :
    (a : ℝ) * x ^ t ≤ (b : ℝ) * x ^ t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (pow_nonneg hx.le t)

private theorem choose_sum (hx : 0 < x) (hx1 : x < 1) (n : ℕ) :
    HasSum (fun t : ℕ => ((t + n).choose n : ℝ) * x ^ t) (1 / (1 - x) ^ (n + 1)) :=
  hasSum_choose_mul_geometric_of_norm_lt_one n (by rwa [Real.norm_eq_abs, abs_of_pos hx])

private theorem series_sum (hx : 0 < x) (hx1 : x < 1) (hf : bounded f) :
    HasSum (fun t => (f t : ℝ) * x ^ t) (series f x) := by
  obtain ⟨n, hn⟩ := hf
  exact (Summable.of_nonneg_of_le (fun t => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.le t))
    (fun t => term_le hx t (hn t)) (choose_sum hx hx1 n).summable).hasSum

/-- Multiplication by x^d inserts d zero coefficients. -/
private theorem series_shift (d : ℕ) (hf : HasSum (fun t => (f t : ℝ) * x ^ t) (series f x)) :
    HasSum (fun t => if d ≤ t then (f (t - d) : ℝ) * x ^ t else 0) (x ^ d * series f x) := by
  rw [← hasSum_nat_add_iff' d, Finset.sum_eq_zero, sub_zero]
  · convert! hf.mul_left (x ^ d) using 1
    funext t
    rw [ite_eq_left (Nat.le_add_left d t), Nat.add_sub_cancel, pow_add]
    ring
  · intro t ht
    exact ite_eq_right (not_le.mpr (Finset.mem_range.mp ht))

/-- Count two families that fit together after a degree shift. -/
theorem series_split (hx : 0 < x) (hx1 : x < 1) (hf : bounded f) (hg : bounded g)
    (hh : bounded h) (hs : ∀ t, g t + h t ≤ f (t + d)) :
    x ^ d * (series g x + series h x) ≤ series f x := by
  rw [mul_add]
  refine hasSum_le ?_ ((series_shift d (series_sum hx hx1 hg)).add
    (series_shift d (series_sum hx hx1 hh))) (series_sum hx hx1 hf)
  intro t
  by_cases ht : d ≤ t
  · rw [ite_eq_left ht, ite_eq_left ht, ← add_mul, ← Nat.cast_add]
    exact term_le hx t (by simpa only [Nat.sub_add_cancel ht] using hs (t - d))
  · rw [ite_eq_right ht, ite_eq_right ht, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.le _)

/-- Bound the cost of one cut by the degree times 1 − x. The unshifted
inequality controls the initial coefficients with t < d. -/
theorem series_cut (hx : 0 < x) (hx1 : x < 1) (hf : bounded f) (hg : bounded g)
    (hgf : ∀ t, g t ≤ f t) (hs : ∀ t, g (t + d) + f t ≤ f (t + d)) :
    series g x ≤ (d : ℝ) * (1 - x) * series f x := by
  have hsum := series_sum hx hx1 hf
  have hcut : series g x + x ^ d * series f x ≤ series f x := by
    refine hasSum_le ?_ ((series_sum hx hx1 hg).add (series_shift d hsum)) hsum
    intro t
    by_cases ht : d ≤ t
    · rw [ite_eq_left ht, ← add_mul, ← Nat.cast_add]
      exact term_le hx t (by simpa only [Nat.sub_add_cancel ht] using hs (t - d))
    · rw [ite_eq_right ht, add_zero]
      exact term_le hx t (hgf t)
  have hb : 1 - x ^ d ≤ (d : ℝ) * (1 - x) := by
    linarith only [one_add_mul_sub_le_pow (by linarith : -1 ≤ x) d]
  exact le_trans (by linarith only [hcut]) (mul_le_mul_of_nonneg_right hb (series_nonneg f hx))

theorem series_lower (hx : 0 < x) (hx1 : x < 1) (hf : bounded f)
    (hl : ∀ t, (t + n).choose n ≤ f t) :
    1 ≤ (1 - x) ^ (n + 1) * series f x := by
  rw [mul_comm, ← div_le_iff₀ (pow_pos (sub_pos.mpr hx1) (n + 1))]
  exact hasSum_le (fun t => term_le hx t (hl t)) (choose_sum hx hx1 n) (series_sum hx hx1 hf)

theorem series_upper (hx : 0 < x) (hx1 : x < 1)
    (hu : ∀ t, f t ≤ (t + n).choose n) :
    (1 - x) ^ (n + 1) * series f x ≤ 1 := by
  rw [mul_comm, ← le_div_iff₀ (pow_pos (sub_pos.mpr hx1) (n + 1))]
  exact hasSum_le (fun t => term_le hx t (hu t)) (series_sum hx hx1 ⟨n, hu⟩) (choose_sum hx hx1 n)

end Thresholds.Bezout
end
