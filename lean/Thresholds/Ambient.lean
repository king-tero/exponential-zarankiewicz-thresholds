import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The ambient union estimates of Section 6. Here D is the product of the terminal
degrees. The estimates start from the bounds for one fixed list and colour pattern. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds

/-- The upper bound on w controls the size of the parameter T. -/
theorem ambient_time_cube {S T w : ℕ} (hS : 0 < S)
    (hroot : 2 * √(6 * (T : ℝ) / S) ≤ w) (hw : w ≤ 4 * S) :
    T ≤ S ^ 3 := by
  have hs : 0 < (S : ℝ) := by exact_mod_cast hS
  have hw' : (w : ℝ) ≤ 4 * S := by exact_mod_cast hw
  have h : √(6 * (T : ℝ) / S) ≤ 2 * S := by linarith
  have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (by positivity), div_le_iff₀ hs] at ht
  have hcube : (T : ℝ) ≤ (S : ℝ) ^ 3 := by nlinarith [Nat.cast_nonneg (α := ℝ) T]
  exact_mod_cast hcube

private theorem ambient_square {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

/-- The binary logarithm bound in multiplicative form, with no logarithm of b at b = 0. -/
theorem ambient_prefactor {S b w v T D : ℕ} (hS : 32 ≤ S) (hb : b ≤ 7 * S)
    (hw : w ≤ 4 * S) (hv : v ≤ w) (hT : T ≤ S ^ 3)
    (hD : D ≤ 2 ^ (2 * w + 3 * v) * T ^ 2) :
    1 + b * 4 ^ b * D ≤ 2 ^ (40 * S) := by
  have hs := ambient_square (show 4 ≤ S by omega)
  have hb' : b ≤ 2 ^ S := (hb.trans (by nlinarith : 7 * S ≤ S ^ 2)).trans hs
  have ht : T ^ 2 ≤ 2 ^ (3 * S) := by
    calc
      _ ≤ (S ^ 3) ^ 2 := Nat.pow_le_pow_left hT 2
      _ = (S ^ 2) ^ 3 := by ring
      _ ≤ (2 ^ S) ^ 3 := Nat.pow_le_pow_left hs 3
      _ = 2 ^ (3 * S) := by rw [← pow_mul, Nat.mul_comm S 3]
  have hc : b * 4 ^ b * D ≤ 2 ^ (38 * S) := by
    calc
      _ ≤ 2 ^ S * (2 ^ 2) ^ b * (2 ^ (2 * w + 3 * v) * 2 ^ (3 * S)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hb') (hD.trans (Nat.mul_le_mul_left _ ht))
      _ = 2 ^ (S + 2 * b + (2 * w + 3 * v + 3 * S)) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ 2 ^ (38 * S) * 2 := by
      have hpos : 0 < 2 ^ (38 * S) := by positivity
      omega
    _ = 2 ^ (38 * S + 1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

/-- The outer exponent pays for the lists, colour patterns and the symmetry loss. -/
theorem ambient_exponent {S b d T : ℕ} (hS : 32 ≤ S) (hd : 2 ≤ d)
    (hb : b ≤ 7 * S) (hT : T = (8 * d - 4) * S ^ 2) :
    b * (d - 1) * S + S + (d - 1) * S ^ 2 + 40 * S + (S ^ 2 + 2) ≤ T := by
  have houter : b * (d - 1) * S + S + (d - 1) * S ^ 2 ≤ 8 * (d - 1) * S ^ 2 + S := by
    calc
      _ ≤ 7 * S * (d - 1) * S + S + (d - 1) * S ^ 2 := by gcongr
      _ = _ := by ring
  have ht : T = 8 * (d - 1) * S ^ 2 + 4 * S ^ 2 := by
    rw [hT, ← add_mul, show 8 * d - 4 = 8 * (d - 1) + 4 by omega]
  have hsave : 40 * S + S + 2 ≤ 3 * S ^ 2 := by nlinarith
  omega

private theorem ambient_absorb {q C : ℝ} {A m F T : ℕ}
    (hq : 2 ≤ q) (hC : C ≤ 2 ^ m) (h : A + m + F ≤ T) :
    q ^ A * (C * q ^ (-(T : ℝ))) ≤ q ^ (-(F : ℝ)) := by
  have hq₀ : 0 < q := by linarith
  have hq₁ : 1 ≤ q := by linarith
  have hc : C ≤ q ^ m := hC.trans (pow_le_pow_left₀ (by norm_num) hq m)
  calc
    _ ≤ q ^ A * (q ^ m * q ^ (-(T : ℝ))) := by gcongr
    _ = q ^ (A + m) / q ^ T := by
      rw [← mul_assoc, ← pow_add, Real.rpow_neg hq₀.le, Real.rpow_natCast, div_eq_mul_inv]
    _ ≤ _ := by
      rw [Real.rpow_neg hq₀.le, Real.rpow_natCast, ← one_div,
        div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
      exact pow_le_pow_right₀ hq₁ h

/-- A free exponent F permits the enlarged edge budget used later in the paper. -/
theorem ambient_union_of_budget {q : ℝ} {S b w v d T D F : ℕ}
    (hq : 2 ≤ q) (hS : 32 ≤ S) (hb : b ≤ 7 * S)
    (hw : w ≤ 4 * S) (hv : v ≤ w) (hT' : T ≤ S ^ 3)
    (hD : D ≤ 2 ^ (2 * w + 3 * v) * T ^ 2)
    (hbudget : b * (d - 1) * S + S + (d - 1) * S ^ 2 + 40 * S + F ≤ T) :
    q ^ (b * (d - 1) * S + S + (d - 1) * S ^ 2) *
      (q ^ (-(2 * (T : ℝ))) + b * 4 ^ b * (D : ℝ) * q ^ (-(T : ℝ))) ≤
      q ^ (-(F : ℝ)) := by
  have hc : 1 + (b : ℝ) * 4 ^ b * D ≤ 2 ^ (40 * S) := by
    exact_mod_cast ambient_prefactor hS hb hw hv hT' hD
  have hq₀ : 0 < q := by linarith
  have hle : q ^ (-(2 * (T : ℝ))) ≤ q ^ (-(T : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) T])
  have h := ambient_absorb hq hc hbudget
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul, one_mul]
  exact add_le_add_left hle _

/-- Ambient union over all lists and colour patterns in the main construction. -/
theorem ambient_union {q : ℝ} {S b w v d T D : ℕ}
    (hq : 2 ≤ q) (hS : 32 ≤ S) (hd : 2 ≤ d) (hb : b ≤ 7 * S)
    (hw : w ≤ 4 * S) (hv : v ≤ w) (hT : T = (8 * d - 4) * S ^ 2)
    (hT' : T ≤ S ^ 3) (hD : D ≤ 2 ^ (2 * w + 3 * v) * T ^ 2) :
    q ^ (b * (d - 1) * S + S + (d - 1) * S ^ 2) *
      (q ^ (-(2 * (T : ℝ))) + b * 4 ^ b * (D : ℝ) * q ^ (-(T : ℝ))) ≤
      q ^ (-((S : ℝ) ^ 2) - 2) := by
  have h := ambient_union_of_budget hq hS hb hw hv hT' hD (ambient_exponent hS hd hb hT)
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, neg_add] at h
  exact h

/-- The auxiliary degree-five condition is checked once, outside the union over lists. -/
theorem ambient_auxiliary {q : ℝ} {P B : ℕ} (hq : 2 ≤ q) (hP : 2 * P ≤ B - P) :
    (P : ℝ) * 2 ^ P * q ^ (-((↑(B - P) : ℝ) + 1)) ≤ q⁻¹ := by
  have hc : (P : ℝ) * 2 ^ P ≤ 2 ^ (2 * P) := by
    have h : (P : ℝ) ≤ 2 ^ P := by exact_mod_cast (Nat.lt_two_pow_self (n := P)).le
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have ha := ambient_absorb (A := 0) (F := 1) (T := B - P + 1) hq hc (by omega)
  have hq₀ : 0 < q := by linarith
  rw [pow_zero, one_mul, Nat.cast_add, Nat.cast_one, Real.rpow_neg hq₀.le 1, Real.rpow_one] at ha
  exact ha

private theorem ambient_double (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ 2 n]
    by_cases hn : n = 0
    · subst n
      norm_num
    · omega

/-- A uniform binary budget for the complete-polynomial alternative. -/
theorem fallback_prefactor {S d T : ℕ} (hT : T = 4 * d * S ^ 2) :
    S * T ^ S ≤ 2 ^ (S + (d + 2 * S) * S) := by
  have hbase : T ≤ 2 ^ (d + 2 * S) := by
    calc
      _ = d * (2 * S) ^ 2 := by rw [hT]; ring
      _ ≤ 2 ^ d * (2 ^ S) ^ 2 :=
        Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left (ambient_double S) 2)
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.mul_comm S 2]
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hbase S)

/-- After paying for all lists, colours and the prefactor there remain S²+2 powers of q. -/
theorem fallback_exponent {S d T : ℕ} (hS : 2 ≤ S) (hd : 2 ≤ d)
    (hT : T = 4 * d * S ^ 2) :
    S * (d - 1) * S + S + (d - 1) * S ^ 2 + (S + (d + 2 * S) * S) + (S ^ 2 + 2) ≤
      T + 1 := by
  have hds : 2 * d * S ≥ d + S + 3 := by nlinarith
  have hgap := Nat.mul_le_mul_right S hds
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
  rw [hT, hk, show 2 + k - 1 = 1 + k by omega]
  rw [hk] at hgap
  nlinarith

/-- Complete-polynomial fallback. The arithmetic holds even for q = 2.
The geometric application must separately satisfy the hypothesis of the symmetry lemma. -/
theorem fallback_union {q : ℝ} {S d T : ℕ}
    (hq : 2 ≤ q) (hS : 2 ≤ S) (hd : 2 ≤ d) (hT : T = 4 * d * S ^ 2) :
    q ^ (S * (d - 1) * S + S + (d - 1) * S ^ 2) *
      (S * (T : ℝ) ^ S * q ^ (-((T : ℝ) + 1))) ≤ q ^ (-((S : ℝ) ^ 2) - 2) := by
  have hc : (S : ℝ) * T ^ S ≤ 2 ^ (S + (d + 2 * S) * S) := by
    exact_mod_cast fallback_prefactor hT
  have h := ambient_absorb hq hc (fallback_exponent hS hd hT)
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
    neg_add ((S : ℝ) ^ 2)] at h
  exact h

/-- When q ≤ 2S the factorial tail pays for every pattern as soon as S ≥ max 4 d. -/
theorem small_field_union {q : ℝ} {d S L : ℕ}
    (hq : 0 < q) (hqS : q ≤ 2 * S) (hS : 4 ≤ S) (hd : d ≤ S) (hL : 4 ^ S ≤ L) :
    q ^ ((d - 1) * S ^ 2 + S) * (1 / ((L + 1).factorial : ℝ)) ≤
      q ^ (-((S : ℝ) ^ 2) - 2) := by
  let n := (d - 1) * S ^ 2 + S + (S ^ 2 + 2)
  have hfour : S ^ 4 ≤ L := by
    calc
      _ = (S ^ 2) ^ 2 := by ring
      _ ≤ (2 ^ S) ^ 2 := Nat.pow_le_pow_left (ambient_square hS) 2
      _ = 4 ^ S := by rw [← pow_mul, Nat.mul_comm S 2, pow_mul]; rfl
      _ ≤ L := hL
  have hbudget : 2 * S + n ≤ L + 1 := by
    dsimp [n]
    have hd' := Nat.mul_le_mul_right (S ^ 2) ((Nat.sub_le d 1).trans hd)
    nlinarith [Nat.mul_le_mul_right (S ^ 3) hS, Nat.mul_le_mul_right (S ^ 2) hS]
  have htail : (2 * S + 1) ^ n ≤ (L + 1).factorial := by
    calc
      _ ≤ (2 * S).factorial * (2 * S + 1) ^ n :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ (2 * S + n).factorial := Nat.factorial_mul_pow_le_factorial
      _ ≤ _ := Nat.factorial_le hbudget
  have htail' : q ^ n ≤ ((L + 1).factorial : ℝ) := by
    refine (pow_le_pow_left₀ hq.le (show q ≤ 2 * S + 1 by linarith) n).trans ?_
    exact_mod_cast htail
  have htarget : -((S : ℝ) ^ 2) - 2 = -(↑(S ^ 2 + 2 : ℕ) : ℝ) := by push_cast; ring
  have hp : 0 < ((L + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [htarget, Real.rpow_neg hq.le, Real.rpow_natCast, ← one_div, ← mul_div_assoc,
    mul_one, div_le_div_iff₀ hp (by positivity), ← pow_add, one_mul]
  exact htail'

end Thresholds
