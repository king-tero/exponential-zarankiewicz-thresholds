import Thresholds.BlockProduct
import Thresholds.Scale

/-! Exact finite comparisons of the thresholds with factorials and powers.
The normalized width and each normalized target are monotone on the main branch. -/

set_option autoImplicit false
set_option warningAsError true
namespace Thresholds
open Finset

/-- `ordinary = false` selects the balanced sided construction. -/
def crossoverT (ordinary : Bool) (s : ℕ) : ℕ :=
  (if ordinary then 12 else 2) * s ^ 2

noncomputable def crossoverW (ordinary : Bool) (s : ℕ) : ℕ :=
  (if ordinary then 2 else 1) * scaleU s (crossoverT ordinary s) + scaleV (crossoverT ordinary s)

def crossoverP (ordinary : Bool) (s : ℕ) : ℕ := if ordinary then (s + 15) / 16 else 0
def crossoverR (ordinary : Bool) (s : ℕ) : ℕ := if ordinary then (s + 3) / 4 else 0

/-- Numerator after dividing the main width by the base to the power `s`. -/
noncomputable def crossoverNum (ordinary : Bool) (s : ℕ) : ℕ :=
  2 ^ crossoverW ordinary s * 3 ^ crossoverR ordinary s * 5 ^ crossoverP ordinary s *
    ∏ i ∈ Icc 1 (crossoverW ordinary s), terminalDegree (crossoverT ordinary s) i

def crossoverDen (ordinary : Bool) (s : ℕ) : ℕ :=
  3 ^ crossoverP ordinary s * 2 ^ crossoverR ordinary s

noncomputable def crossoverWidth (ordinary : Bool) (s : ℕ) : ℕ :=
  if ordinary = true ∧ s < 32 then (8 * s ^ 2) ^ s
  else (if ordinary then 4 else 2) ^ s * crossoverNum ordinary s / crossoverDen ordinary s

namespace Crossover

def base (o : Bool) : ℕ := if o then 4 else 2
def start (o : Bool) : ℕ := if o then 32 else 2
def target (power s : ℕ) : ℕ := if power = 0 then (s - 1).factorial else power ^ s

variable {o : Bool} {s a b : ℕ}

theorem u_le_iff {u : ℕ} (hs : 0 < s) :
    scaleU s (crossoverT o s) ≤ u ↔ 6 * (if o then 12 else 2) * s ≤ u ^ 2 := by
  have hpos : (0 : ℝ) < s := by exact_mod_cast hs
  rw [scaleU, Nat.ceil_le, Real.sqrt_le_iff, and_iff_right (Nat.cast_nonneg _),
    div_le_iff₀ hpos]
  norm_cast
  rw [crossoverT, show 6 * ((if o then 12 else 2) * s ^ 2) =
    6 * (if o then 12 else 2) * s * s by ring]
  exact mul_le_mul_iff_left₀ hs

private theorem time_mono (o : Bool) (hab : a ≤ b) : crossoverT o a ≤ crossoverT o b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab 2)

theorem w_mono (o : Bool) (ha : 0 < a) (hab : a ≤ b) :
    crossoverW o a ≤ crossoverW o b := by
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    apply (u_le_iff ha).mpr
    exact (Nat.mul_le_mul_left _ hab).trans ((u_le_iff (ha.trans_le hab)).mp le_rfl)
  · exact scaleV_le_iff.mpr ((Nat.mul_le_mul_left 24 (time_mono o hab)).trans
      (scaleV_fourth (crossoverT o b)))

private theorem product_mono (o : Bool) (ha : 0 < a) (hab : a ≤ b) :
    (∏ i ∈ Icc 1 (crossoverW o a), terminalDegree (crossoverT o a) i) ≤
    (∏ i ∈ Icc 1 (crossoverW o b), terminalDegree (crossoverT o b) i) := by
  refine le_trans (b := ∏ i ∈ Icc 1 (crossoverW o a), terminalDegree (crossoverT o b) i) ?_ ?_
  · refine prod_le_prod fun i hi => ?_
    have hp : 0 < i := (mem_Icc.mp hi).1
    obtain ⟨h4, ht⟩ := terminalDegree_spec (crossoverT o b) hp
    exact terminalDegree_le hp h4 ((time_mono o hab).trans ht)
  · refine prod_le_prod_of_subset_of_one_le (Icc_subset_Icc le_rfl (w_mono o ha hab)) ?_
    intro i hi _
    exact le_trans (by decide : 1 ≤ 4)
      (terminalDegree_spec (crossoverT o b) (mem_Icc.mp hi).1).1

private theorem pow_ratio {x y : ℕ} (hxy : y ≤ x) (hab : a ≤ b) :
    x ^ a * y ^ b ≤ x ^ b * y ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, pow_add, ← mul_assoc, mul_right_comm (x ^ a) (x ^ d)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy _)

/-- The normalized width is nondecreasing before taking the integer part. -/
theorem normalized_mono (o : Bool) (ha : 0 < a) (hab : a ≤ b) :
    crossoverNum o a * crossoverDen o b ≤ crossoverNum o b * crossoverDen o a := by
  have hp : crossoverP o a ≤ crossoverP o b := by
    cases o <;> simp [crossoverP]
    omega
  have hr : crossoverR o a ≤ crossoverR o b := by
    cases o <;> simp [crossoverR]
    omega
  have h := Nat.mul_le_mul
    (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (w_mono o ha hab))
        (pow_ratio (by decide : 2 ≤ 3) hr))
      (pow_ratio (by decide : 3 ≤ 5) hp))
    (product_mono o ha hab)
  unfold crossoverNum crossoverDen
  exact le_trans (le_of_eq (by ring)) (le_trans h (le_of_eq (by ring)))

private theorem base_le_start (o : Bool) : base o ≤ start o := by cases o <;> decide
private theorem base_pos (o : Bool) : 0 < base o := by cases o <;> decide
private theorem den_pos (o : Bool) (s : ℕ) : 0 < crossoverDen o s := by
  unfold crossoverDen
  positivity

private theorem target_mono {p : ℕ} (hp : p = 0 ∨ base o ≤ p) (ha : base o ≤ a)
    (hab : a ≤ b) : target p a * base o ^ b ≤ target p b * base o ^ a := by
  by_cases hzero : p = 0
  · simp only [target, ite_eq_left hzero]
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hn' := ha.trans hn
      have hn1 : 1 ≤ n := (base_pos o).trans_le hn'
      have hfact : n.factorial = n * (n - 1).factorial := by
        simpa only [Nat.sub_add_cancel hn1] using Nat.factorial_succ (n - 1)
      rw [Nat.add_sub_cancel, hfact, pow_succ, ← mul_assoc, mul_assoc n,
        mul_comm n]
      exact Nat.mul_le_mul ih hn'
  · simp only [target, ite_eq_right hzero]
    exact pow_ratio (hp.resolve_left hzero) hab

private theorem width_lt_iff {y : ℕ} (hs : start o ≤ s) :
    crossoverWidth o s < y ↔ crossoverNum o s * base o ^ s < y * crossoverDen o s := by
  have hm : ¬ (o = true ∧ s < 32) := by
    rintro ⟨rfl, h⟩
    exact h.not_ge hs
  rw [crossoverWidth, ite_eq_right hm, Nat.div_lt_iff_lt_mul (den_pos o s), mul_comm _ (crossoverNum o s)]
  rfl

private theorem interpolate {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℕ}
    (h₁ : 0 < y₁) (h₂ : 0 < y₂) (h₃ : 0 < y₃) (h₄ : 0 < y₄)
    (hl : x₁ * y₂ ≤ x₂ * y₁) (hc : x₂ * y₃ < x₃ * y₂) (hr : x₃ * y₄ ≤ x₄ * y₃) :
    x₁ * y₄ < x₄ * y₁ := by
  apply (Nat.mul_lt_mul_right (Nat.mul_pos h₂ h₃)).mp
  calc
    _ = x₁ * y₂ * (y₄ * y₃) := by ring
    _ ≤ x₂ * y₁ * (y₄ * y₃) := Nat.mul_le_mul_right _ hl
    _ = x₂ * y₃ * (y₁ * y₄) := by ring
    _ < x₃ * y₂ * (y₁ * y₄) := (Nat.mul_lt_mul_right (Nat.mul_pos h₁ h₄)).mpr hc
    _ = x₃ * y₄ * (y₂ * y₁) := by ring
    _ ≤ x₄ * y₃ * (y₂ * y₁) := Nat.mul_le_mul_right _ hr
    _ = _ := by ring

/-- If the normalized width at the right endpoint is below the normalized target
at the left endpoint then the comparison holds throughout. The reverse test proves
failure throughout, including equality. -/
theorem interval_iff {p : ℕ} {win : Bool} (hp : p = 0 ∨ base o ≤ p)
    (ha : start o ≤ a) (hl : a ≤ s) (hr : s ≤ b)
    (h : (crossoverNum o (if win then b else a) * base o ^ (if win then a else b) <
      target p (if win then a else b) * crossoverDen o (if win then b else a)) ↔ win = true) :
    crossoverWidth o s < target p s ↔ win = true := by
  have hbase := (base_le_start o).trans ha
  have hpos := (base_pos o).trans_le hbase
  have hpow : ∀ n : ℕ, 0 < base o ^ n := fun n => Nat.pow_pos (base_pos o)
  rw [width_lt_iff (ha.trans hl)]
  cases win
  · constructor
    · intro hs
      exact h.mp (interpolate (den_pos o a) (den_pos o s) (hpow s) (hpow b)
        (normalized_mono o hpos hl) hs (target_mono hp (hbase.trans hl) hr))
    · intro hfalse
      contradiction
  · exact iff_of_true (interpolate (den_pos o s) (den_pos o b) (hpow a) (hpow s)
      (normalized_mono o (hpos.trans_le hl) hr) (h.mpr rfl) (target_mono hp hbase hl)) rfl

/-- One interpolation interval, encoded by its inclusive right endpoint, the two
rounded roots at the width endpoint, and the constant runs of terminal degrees. -/
structure Row where
  last : ℕ
  u : ℕ
  v : ℕ
  runs : List (ℕ × ℕ)

private def rowWidth (o : Bool) (row : Row) : ℕ :=
  (if o then 2 else 1) * row.u + row.v

private def validEndpoint (o : Bool) (p : ℕ) (win : Bool) (x y : ℕ) (row : Row) : Bool :=
  let t := crossoverT o x
  let m := 6 * (if o then 12 else 2) * x
  let w := rowWidth o row
  let num := 2 ^ w * 3 ^ crossoverR o x * 5 ^ crossoverP o x * runsProduct row.runs
  decide ((row.u - 1) ^ 2 < m ∧ m ≤ row.u ^ 2 ∧
    (row.v - 1) ^ 4 < 24 * t ∧ 24 * t ≤ row.v ^ 4) &&
  validRuns t w row.runs &&
  decide (num * base o ^ y < target p y * crossoverDen o x ↔ win = true)

private theorem endpoint_iff {p x y : ℕ} {win : Bool} {row : Row} (hx : 0 < x)
    (h : validEndpoint o p win x y row = true) :
    crossoverNum o x * base o ^ y < target p y * crossoverDen o x ↔ win = true := by
  simp only [validEndpoint, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hul, hur, hvl, hvr⟩, hruns⟩, hc⟩ := h
  have hu : scaleU x (crossoverT o x) = row.u := by
    apply le_antisymm ((u_le_iff hx).mpr hur)
    by_contra! hlt
    exact hul.not_ge ((u_le_iff hx).mp (by omega))
  have hv : scaleV (crossoverT o x) = row.v := by
    apply le_antisymm (scaleV_le_iff.mpr hvr)
    by_contra! hlt
    exact hvl.not_ge (scaleV_le_iff.mp (by omega))
  have hw : crossoverW o x = rowWidth o row := by
    rw [crossoverW, hu, hv]
    rfl
  rw [crossoverNum, hw, block_product_eq _ _ row.runs hruns]
  exact hc

/-- Check a consecutive list of interpolation intervals covering `[a,b]`. -/
def validSpan (o : Bool) (p : ℕ) (win : Bool) (a b : ℕ) : List Row → Bool
  | [] => decide (b < a)
  | row :: rows =>
    decide (a ≤ row.last) &&
    validEndpoint o p win (if win then row.last else a) (if win then a else row.last) row &&
    validSpan o p win (row.last + 1) b rows

theorem span_iff {p : ℕ} {win : Bool} (rows : List Row) (hp : p = 0 ∨ base o ≤ p)
    (ha : start o ≤ a) (h : validSpan o p win a b rows = true)
    (hl : a ≤ s) (hr : s ≤ b) :
    crossoverWidth o s < target p s ↔ win = true := by
  induction rows generalizing a with
  | nil =>
    simp only [validSpan, decide_eq_true_eq] at h
    omega
  | cons row rows ih =>
    simp only [validSpan, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hab, hc⟩, hrows⟩ := h
    rcases le_or_gt s row.last with hle | hgt
    · apply interval_iff hp ha hl hle
      have hpos := (base_pos o).trans_le ((base_le_start o).trans ha)
      exact endpoint_iff (by split <;> omega) hc
    · exact ih (ha.trans (hab.trans (Nat.le_succ _))) hrows hgt

/-- Below the ordinary main branch both strict comparisons fail. -/
theorem fallback (hs : 2 ≤ s) (ht : s < 32) :
    (s - 1).factorial ≤ crossoverWidth true s ∧ 9 ^ s ≤ crossoverWidth true s := by
  rw [crossoverWidth, ite_eq_left ⟨rfl, ht⟩]
  have hsq : 4 ≤ s ^ 2 := Nat.pow_le_pow_left hs 2
  have hbound : s ≤ s ^ 2 := Nat.le_self_pow (by decide) _
  constructor
  · exact (Nat.factorial_le_pow (s - 1)).trans
      ((Nat.pow_le_pow_left (show s - 1 ≤ 8 * s ^ 2 by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.sub_le s 1)))
  · exact Nat.pow_le_pow_left (by omega) _

end Crossover
end Thresholds

