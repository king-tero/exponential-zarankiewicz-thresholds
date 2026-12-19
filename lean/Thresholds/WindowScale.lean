import Thresholds.WindowDefs

/-! Rescaling the rectangular mean and its powers. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window

variable {s t a b : ℕ} {z w N : ℝ}

theorem scaled_mean (hs : 1 ≤ s) (hz : 0 < z) (hw : 0 < w) (hN : 0 ≤ N)
    (ht : (t : ℝ) ≤ z*w^s) :
    (t : ℝ)^(1/(s : ℝ)) * N^(1-1/(s : ℝ)) ≤ z*w*(N/z)^(1-1/(s : ℝ)) := by
  have hs₀ : (s : ℝ) ≠ 0 := by positivity
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) ht
    (by positivity : 0 ≤ 1/(s : ℝ))) (Real.rpow_nonneg hN _)).trans_eq ?_
  rw [Real.mul_rpow hz.le (pow_nonneg hw.le s), ← Real.rpow_natCast_mul hw.le,
    mul_one_div_cancel hs₀, Real.rpow_one, Real.div_rpow hN hz.le,
    ← mul_div_assoc, eq_div_iff (Real.rpow_pos_of_pos hz _).ne']
  calc
    _ = z^(1/(s : ℝ)) * z^(1-1/(s : ℝ)) * w * N^(1-1/(s : ℝ)) := by ac_rfl
    _ = _ := by rw [← Real.rpow_add hz, add_sub_cancel, Real.rpow_one]

theorem scaled_power (hs : 2 ≤ s) (hN : 0 ≤ N) (a b : ℕ) :
    (N^(1-1/(s : ℝ)))^((a : ℝ)*((s : ℝ)-b)/((s : ℝ)-1)) =
      N^((a : ℝ)*((s : ℝ)-b)/s) := by
  have hs₁ : (s : ℝ)-1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (show 1 < s by omega))).ne'
  rw [← Real.rpow_mul hN]
  congr 1
  field_simp

theorem scale_ge (hs : s < a) (hb : b < s) : 1 ≤ (a : ℝ)*((s : ℝ)-b)/s := by
  have h : 1 ≤ (s : ℝ)-b := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+b ≤ s by omega)
  exact (one_le_div (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hb))).mpr
    ((Nat.cast_le.mpr hs.le).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h))

end Thresholds.Window
