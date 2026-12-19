import Thresholds.SidedDefs

/-! Real power estimates for the one-sided density bound. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Sided
open Real

theorem root_le_iff {n q s : ℕ} (hs : 0 < s) :
    (n : ℝ) ^ (1 / (s : ℝ)) ≤ q ↔ n ≤ q ^ s := by
  rw [one_div, rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hs), rpow_natCast]
  exact_mod_cast Iff.rfl

theorem workload {z n q s : ℕ} {a : ℝ} (hn : 1 ≤ n) (hs : 2 ≤ s) (ha : 1 ≤ a)
    (hz : (z : ℝ) ≤ (n : ℝ) ^ (a * s)) (hx : (n : ℝ) ^ (1 / (s : ℝ)) ≤ q) :
    (z : ℝ) ≤ (q : ℝ) ^ ((targetT s a : ℝ) / 2) := by
  have hq : (1 : ℝ) ≤ q := (one_le_rpow (by exact_mod_cast hn) (by positivity)).trans hx
  have hns : (n : ℝ) ≤ (q : ℝ) ^ s := by
    exact_mod_cast (root_le_iff (by omega : 0 < s)).mp hx
  calc
    _ ≤ (n : ℝ) ^ (a * s) := hz
    _ ≤ ((q : ℝ) ^ s) ^ (a * s) := rpow_le_rpow (Nat.cast_nonneg _) hns
      (mul_nonneg (zero_le_one.trans ha) (Nat.cast_nonneg _))
    _ = (q : ℝ) ^ ((s : ℝ) * (a * s)) := by rw [rpow_natCast_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
      apply rpow_le_rpow_of_exponent_le hq
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), targetT]
      exact le_trans (le_of_eq (by ring)) (Nat.le_ceil (2 * a * (s : ℝ)^2))

theorem row_bound {m n s : ℕ} {a : ℝ} (hm : (m : ℝ) ≤ (n : ℝ) ^ a) :
    ((m ^ s : ℕ) : ℝ) ≤ (n : ℝ) ^ (a * s) := by
  rw [Nat.cast_pow, rpow_mul_natCast (Nat.cast_nonneg _)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hm s

theorem arity_bound {m n q s : ℕ} {a : ℝ} (hn : 1 ≤ n) (hs : 2 ≤ s) (ha : 1 ≤ a)
    (hm : (m : ℝ) ≤ (n : ℝ) ^ a) (hx : (n : ℝ) ^ (1 / (s : ℝ)) ≤ q) :
    (m : ℝ) ^ s ≤ (q : ℝ) ^ ((targetT s a : ℝ) / 2) := by
  simpa only [Nat.cast_pow] using workload hn hs ha (row_bound (s := s) hm) hx

/-- Compare the lower count at q with the target scale at the real root.
The upper bound on q is multiplied by E, which is always nonnegative. -/
theorem transfer_density {m n q s E : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 0 < δ)
    (hx : (n : ℝ) ^ (1 / (s : ℝ)) ≤ q)
    (hq : (q : ℝ) ≤ (1+δ) * (n : ℝ) ^ (1 / (s : ℝ)))
    (hv : 1 / √(q : ℝ) ≤ δ)
    (he : (1 - 1 / √(q : ℝ)) * m * n ≤ (q : ℝ) * E) :
    (1-2*δ) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) ≤ (E : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hx' := one_le_rpow hn' (one_div_pos.mpr hs').le
  have hδ : (1+δ) * (1-2*δ) ≤ 1 - 1 / √(q : ℝ) := by
    linarith only [hv, mul_nonneg hd.le hd.le]
  apply le_of_mul_le_mul_left _ (((zero_lt_one.trans_le hx').trans_le hx).trans_le hq)
  calc
    _ = (1+δ) * (1-2*δ) * m * ((n : ℝ) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (1 - 1 / (s : ℝ))) := by
      ring
    _ = (1+δ) * (1-2*δ) * m * n := by
      rw [← rpow_add (zero_lt_one.trans_le hn'), show (1 : ℝ) / s + (1 - 1 / s) = 1 by ring,
        rpow_one]
    _ ≤ (1 - 1 / √(q : ℝ)) * m * n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    _ ≤ _ := he.trans (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _))

end Thresholds.Sided
