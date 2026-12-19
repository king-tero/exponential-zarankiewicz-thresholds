import Thresholds.Exact

/-! Comparison of the two ordinary constructions, including the switch at 32. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds
open Crossover Finset Real

variable {s : ℕ}

/-- This lower estimate is used when the number of colours is small. -/
theorem ordinary_width_lower (hs : 2 ≤ s) : 4 ^ s ≤ ordinaryWidth s := by
  rw [ordinary_width_eq, crossoverWidth]
  split
  · exact Nat.pow_le_pow_left (by have : 1 ≤ s ^ 2 := Nat.pow_pos (by omega); omega) s
  · rw [Nat.le_div_iff_mul_le (show 0 < crossoverDen true s by unfold crossoverDen; positivity)]
    apply Nat.mul_le_mul_left
    have hp : 1 ≤ ∏ i ∈ Icc 1 (crossoverW true s), terminalDegree (crossoverT true s) i := by
      apply Finset.one_le_prod
      intro i hi
      exact le_trans (by decide : 1 ≤ 4) (terminalDegree_spec _ (mem_Icc.mp hi).1).1
    have hw : 1 ≤ 2 ^ crossoverW true s := Nat.pow_pos (by decide)
    unfold crossoverDen crossoverNum
    have le₁ := Nat.pow_le_pow_left (by decide : 3 ≤ 5) (crossoverP true s)
    have le₂ := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (crossoverR true s)
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw le₂) le₁) hp

private theorem overlap_low {a b : ℕ} {rows : List Row} (ha : 32 ≤ a)
    (hl : a ≤ s) (hr : s ≤ b)
    (h : validSpan true (8 * b ^ 2 + 1) false a b rows = true) :
    (8 * s ^ 2) ^ s < ordinaryWidth s := by
  have hb : 0 < b := by omega
  have hpow : 1 ≤ b ^ 2 := Nat.pow_pos hb
  have hc := span_iff rows (Or.inr (by unfold base; simp; omega)) ha h hl hr
  rw [ordinary_width_eq]
  have hn : ¬ crossoverWidth true s < (8 * b ^ 2 + 1) ^ s := by
    intro hlt
    apply Bool.false_ne_true
    apply hc.mp
    simpa [target] using hlt
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left
    (Nat.lt_succ_of_le (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hr 2))) (by omega))
    (le_of_not_gt hn)

private theorem overlap_high {a b : ℕ} {rows : List Row} (ha : 32 ≤ a)
    (hl : a ≤ s) (hr : s ≤ b)
    (h : validSpan true (8 * a ^ 2) true a b rows = true) :
    ordinaryWidth s < (8 * s ^ 2) ^ s := by
  have hpow : 1 ≤ a ^ 2 := Nat.pow_pos (by omega)
  have hc := span_iff rows (Or.inr (by unfold base; simp; omega)) ha h hl hr
  rw [ordinary_width_eq]
  have ht : crossoverWidth true s < (8 * a ^ 2) ^ s := by
    simpa [target, show 8 * a^2 ≠ 0 by omega] using hc.mpr rfl
  exact ht.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hl 2)) _)


private theorem overlap_tail (hs : 49 ≤ s) : ordinaryWidth s < (8 * s ^ 2) ^ s := by
  have h49 : (49 : ℝ) ≤ s := by exact_mod_cast hs
  have h7 : 7 ≤ √(s : ℝ) := le_sqrt_of_sq_le (by linarith)
  have hpow : 84 * √(s : ℝ) ≤ 12 * s := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg s)]
  have hg : 0 ≤ graphScaleBase := le_trans (by norm_num) graphScaleBase_ge_four
  have hbase : graphScaleBase * ((2 : ℝ) ^ (12 : ℕ)) < 8 * (s : ℝ)^2 := by
    nlinarith [graphScaleBase_digits.2]
  have hc : (ordinaryWidth s : ℝ) < (8 * (s : ℝ)^2)^s := by
    calc
      _ ≤ _ := ordinary_width_bound (by omega)
      _ ≤ graphScaleBase ^ s * 2 ^ ((12 : ℝ) * s) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow)
          (pow_nonneg hg _)
      _ = (graphScaleBase * (2 : ℝ) ^ (12 : ℕ)) ^ s := by
        rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
        norm_cast
      _ < _ := pow_lt_pow_left₀ hbase (by positivity) (by omega)
  exact_mod_cast hc

/-- The full polynomial construction is strictly cheaper at exactly seven sizes. -/
theorem ordinary_overlap (hs : 32 ≤ s) :
    (8 * s ^ 2) ^ s < ordinaryWidth s ↔ s ≤ 38 := by
  rcases le_or_gt s 35 with h|h
  · exact iff_of_true (overlap_low (rows := overlap32) (by decide : 32 ≤ 32)
      hs h (by decide +kernel)) (by omega)
  rcases le_or_gt s 37 with h'|h'
  · exact iff_of_true (overlap_low (a := 36) (rows := overlap36) (by decide)
      (by omega) h' (by decide +kernel)) (by omega)
  rcases le_or_gt s 38 with h''|h''
  · exact iff_of_true (overlap_low (a := 38) (rows := overlap38) (by decide)
      (by omega) h'' (by decide +kernel)) h''
  apply iff_of_false _ (by omega)
  apply not_lt.mpr
  apply le_of_lt
  rcases le_or_gt s 40 with h₁|h₁
  · exact overlap_high (a := 39) (rows := overlap39) (by decide) (by omega) h₁ (by decide +kernel)
  rcases le_or_gt s 45 with h₂|h₂
  · exact overlap_high (a := 41) (rows := overlap41) (by decide) (by omega) h₂ (by decide +kernel)
  rcases le_or_gt s 48 with h₃|h₃
  · exact overlap_high (a := 46) (rows := overlap46) (by decide) (by omega) h₃ (by decide +kernel)
  exact overlap_tail (by omega)

end Thresholds

