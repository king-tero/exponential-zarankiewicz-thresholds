import Thresholds.Bounds
import Thresholds.Comparisons
import Thresholds.Crossover

/-! The finite interval certificates and the analytic estimates meet at the same
integer products. This file proves all four comparisons without an upper cutoff. -/

set_option autoImplicit false
set_option warningAsError true
namespace Thresholds
open Real

theorem balanced_product_eq (s : ℕ) : sidedWidth 1 s = crossoverWidth false s := by
  have hT : ⌈2 * (s : ℝ)^2⌉₊ = 2 * s ^ 2 := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow, ← Nat.cast_mul,
      Nat.ceil_natCast]
  simp [sidedWidth, hT, degreeProduct, crossoverWidth, crossoverNum, crossoverDen,
    crossoverP, crossoverR, crossoverW, crossoverT, pow_add, mul_assoc]

private theorem ceil16 (s : ℕ) : lowerCuts s = (s + 15) / 16 := by
  apply le_antisymm
  · rw [lowerCuts, Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    exact_mod_cast (by omega : s ≤ (s + 15) / 16 * 16)
  · have hh : (s : ℝ) / 16 ≤ lowerCuts s := Nat.le_ceil _
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)] at hh
    have : s ≤ lowerCuts s * 16 := by exact_mod_cast hh
    omega

private theorem ceil4 (s : ℕ) : cubicRows s = (s + 3) / 4 := by
  apply le_antisymm
  · rw [cubicRows, Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact_mod_cast (by omega : s ≤ (s + 3) / 4 * 4)
  · have hh : (s : ℝ) / 4 ≤ cubicRows s := Nat.le_ceil _
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)] at hh
    have : s ≤ cubicRows s * 4 := by exact_mod_cast hh
    omega

/-- The ordinary degree product is already integral before taking its floor. -/
theorem ordinary_divisible (s : ℕ) : crossoverDen true s ∣ 4 ^ s * crossoverNum true s := by
  have hp : crossoverP true s ≤ crossoverR true s := by
    simp only [crossoverP, crossoverR, ↓reduceIte]
    omega
  have hr : crossoverR true s ≤ 2 * s := by
    simp only [crossoverR, ↓reduceIte]
    omega
  have ha := pow_dvd_pow 3 hp
  have hb : 2 ^ crossoverR true s ∣ 4 ^ s := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact pow_dvd_pow _ hr
  unfold crossoverDen crossoverNum
  rw [mul_comm (3 ^ _)]
  exact mul_dvd_mul hb (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _) _)

private theorem degree_identity (s P R w D : ℕ) :
    ((2 : ℝ) ^ (2 * s + P + w) * (3 / 2) ^ R * (5 / 6) ^ P * D) =
    (4 : ℝ) ^ s * (2 ^ w * 3 ^ R * 5 ^ P * D) / (3 ^ P * 2 ^ R) := by
  rw [pow_add, pow_add, pow_mul, show (2 : ℝ)^2 = 4 by norm_num,
    div_pow, div_pow, show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]
  field_simp

theorem ordinary_product_eq {s : ℕ} (hs : 32 ≤ s) :
    ordinaryProduct s = (crossoverWidth true s : ℝ) := by
  rw [crossoverWidth, ite_eq_right (by simp [not_lt.mpr hs]), ite_eq_left rfl,
    Nat.cast_div_charZero (ordinary_divisible s)]
  unfold ordinaryProduct
  dsimp only
  rw [ceil16, ceil4, degree_identity]
  unfold degreeProduct
  rw [crossoverNum, crossoverDen]
  push_cast
  rfl

theorem ordinary_width_eq (s : ℕ) : ordinaryWidth s = crossoverWidth true s := by
  by_cases hs : s < 32
  · simp [ordinaryWidth, crossoverWidth, hs]
  · rw [ordinaryWidth, ite_eq_right hs, ordinary_product_eq (le_of_not_gt hs), Nat.floor_natCast]

private lemma balanced_tail {s : ℕ} (hs : 4676 ≤ s) : sidedWidth 1 s < 3 ^ s := by
  have h := sided_width_bound (S := s) (a := 1) (by omega) le_rfl
  rw [one_mul] at h
  exact_mod_cast h.trans_lt (sided_crossover hs)

private lemma ordinary_tail {s : ℕ} (hs : 7383 ≤ s) : ordinaryWidth s < 9 ^ s := by
  have h := ordinary_width_bound (S := s) (by omega)
  exact_mod_cast h.trans_lt (ordinary_crossover hs)

theorem balanced_below_factorial {s : ℕ} (hs : 2 ≤ s) :
    sidedWidth 1 s < (s - 1).factorial ↔ 51 ≤ s := by
  by_cases ht : s ≤ 4900
  · rw [balanced_product_eq]
    exact sided_crossover_factorial hs ht
  · exact iff_of_true ((balanced_tail (by omega)).trans (three_pow_lt_factorial (by omega)))
      (by omega)

theorem balanced_below_three {s : ℕ} (hs : 2 ≤ s) :
    sidedWidth 1 s < 3 ^ s ↔ 1318 ≤ s := by
  by_cases ht : s ≤ 4900
  · rw [balanced_product_eq]
    exact sided_crossover_power hs ht
  · exact iff_of_true (balanced_tail (by omega)) (by omega)

theorem ordinary_below_factorial {s : ℕ} (hs : 2 ≤ s) :
    ordinaryWidth s < (s - 1).factorial ↔ 252 ≤ s := by
  by_cases ht : s ≤ 8100
  · rw [ordinary_width_eq]
    exact ordinary_crossover_factorial hs ht
  · exact iff_of_true ((ordinary_tail (by omega)).trans (nine_pow_lt_factorial (by omega)))
      (by omega)

theorem ordinary_below_nine {s : ℕ} (hs : 2 ≤ s) :
    ordinaryWidth s < 9 ^ s ↔ (4649 ≤ s ∧ s ≤ 4656) ∨ 4659 ≤ s := by
  by_cases ht : s ≤ 8100
  · rw [ordinary_width_eq]
    exact ordinary_crossover_power hs ht
  · exact iff_of_true (ordinary_tail (by omega)) (by omega)

end Thresholds
