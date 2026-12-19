import Thresholds.CompressionKernels
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Universal lists of product spans and the finite union bound for Lemma 8. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds

open Module LinearMap

noncomputable section

/-- Clear the common denominator D in the union bound. -/
theorem compression_union {I X : Type*} [Fintype I] [Fintype X] [Nonempty X]
    {C D : ℕ} (bad : I → X → Prop) [∀ i, Fintype {x // bad i x}]
    (hcount : ∀ i, Fintype.card {x // bad i x} * D ≤ C * Fintype.card X)
    (hsmall : Fintype.card I * C < D) :
    ∃ x, ∀ i, ¬ bad i x := by
  by_contra! h
  let forget : (Σ i, {x // bad i x}) → X := fun t ↦ t.2.val
  have hsurj : Function.Surjective forget := by
    intro x
    obtain ⟨i, hi⟩ := h x
    exact ⟨⟨i, x, hi⟩, rfl⟩
  have hcover := Fintype.card_le_of_surjective forget hsurj
  rw [Fintype.card_sigma] at hcover
  have hle : Fintype.card X * D ≤ Fintype.card I * C * Fintype.card X := by
    apply (Nat.mul_le_mul_right D hcover).trans
    rw [Finset.sum_mul, mul_assoc]
    convert Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hcount i) using 1
    simp
  rw [mul_comm (Fintype.card X) D] at hle
  exact (Nat.mul_lt_mul_of_pos_right hsmall (Fintype.card_pos (α := X))).not_ge hle

/-- Sample size prescribed in Lemma 8. -/
def compressionSize (l : ℕ) : ℕ := ⌈Real.sqrt ((l : ℝ) + 2)⌉₊

/-- Thus each codimension is at most 4√l and the list costs at most 4l√l. -/
theorem compression_size_le {l : ℕ} (hl : 1 ≤ l) :
    (compressionSize l : ℝ) ≤ 2 * Real.sqrt l := by
  by_cases h : l ≤ 2
  · have h₁ : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have h₂ : (l : ℝ) ≤ 2 := by exact_mod_cast h
    have hp : compressionSize l ≤ 2 := by
      apply Nat.ceil_le.mpr
      norm_num
      exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [h₂])
    have hp' : (compressionSize l : ℝ) ≤ 2 := by exact_mod_cast hp
    have hs : 1 ≤ Real.sqrt l := Real.le_sqrt_of_sq_le (by linarith only [h₁])
    linarith only [hp', hs]
  · have h₃ : (3 : ℝ) ≤ l := by exact_mod_cast Nat.lt_of_not_ge h
    have hs : 5 / 3 ≤ Real.sqrt l := Real.le_sqrt_of_sq_le (by linarith only [h₃])
    have hroot : Real.sqrt ((l : ℝ) + 2) ≤ 2 * Real.sqrt l - 1 := by
      apply (Real.sqrt_le_left (by linarith only [hs])).mpr
      linarith only [hs, Real.sq_sqrt (Nat.cast_nonneg l), sq_nonneg (Real.sqrt l - 5 / 3)]
    unfold compressionSize
    linarith only [hroot, Nat.ceil_lt_add_one (Real.sqrt_nonneg ((l : ℝ) + 2))]

/-- The union over all q^l functionals is small in both field-size regimes. -/
theorem compression_budget {l q : ℕ} (h₂ : 1 < q) (hq : l < q ∨ 2 * compressionSize l ≤ q) :
    q ^ l * (compressionSize l + 1) < q ^ (compressionSize l ^ 2) := by
  have hs : l + 2 ≤ compressionSize l ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg ((l : ℝ) + 2))
      (Nat.le_ceil (Real.sqrt ((l : ℝ) + 2))) 2
    rw [Real.sq_sqrt (by positivity)] at h
    unfold compressionSize
    exact_mod_cast h
  have hsq : q + 1 < q ^ 2 := by nlinarith
  have hp : compressionSize l ≤ q := by
    rcases hq with hq | hq
    case inr => omega
    apply Nat.ceil_le.mpr
    apply (Real.sqrt_le_left (by positivity)).mpr
    exact_mod_cast (show l + 2 ≤ q ^ 2 by omega)
  calc
    _ < q ^ l * q ^ 2 :=
      Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) _)
    _ = q ^ (l + 2) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hs

variable (K E : Type*) [Field K] [CommRing E] [Algebra K E]

/-- The span of all cross-products of two samples in the ambient algebra. -/
def compressionSpan {p : ℕ} (s : (Fin p → E) × (Fin p → E)) : Submodule K E :=
  Submodule.span K (Set.range (fun a : Fin p × Fin p ↦ s.1 a.1 * s.2 a.2))

/-- This list is fixed before the subspaces U and V are chosen. -/
def compressionRecords [Fintype E] (p : ℕ) : Finset (Submodule K E) :=
  open scoped Classical in Finset.univ.image (compressionSpan K E (p := p))

variable {K E} [Fintype K] [Fintype E]

theorem compression_records_card (p : ℕ) :
    (compressionRecords K E p).card ≤ Fintype.card K ^ (2 * p * finrank K E) := by
  unfold compressionRecords
  apply Finset.card_image_le.trans
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Module.card_eq_pow_finrank (K := K) (V := E), ← pow_mul, ← pow_add]
  exact le_of_eq (congrArg (fun n ↦ Fintype.card K ^ n) (by ring))

/-- A sample which detects every high-rank form supplies a member of the list. -/
theorem compression_record [FiniteDimensional K E] {p : ℕ}
    (U V : Submodule K E) (hq : finrank K E < Fintype.card K ∨ 2 * p ≤ Fintype.card K)
    (s : (Fin p → U) × (Fin p → V))
    (hs : ∀ φ : Dual K E, 2 * p ≤ finrank K (range (compressionForm U V φ)) →
      ¬ ∀ i j, compressionForm U V φ (s.1 i) (s.2 j) = 0) :
    ∃ N ∈ compressionRecords K E p, N ≤ U * V ∧
      ∃ U₀ V₀ : Submodule K E, U₀ ≤ U ∧ V₀ ≤ V ∧ U₀ * V₀ ≤ N ∧
        finrank K U - finrank K U₀ ≤ 2 * p - 1 ∧ finrank K V - finrank K V₀ ≤ 2 * p - 1 ∧
        (U = V → U₀ = V₀) := by
  let t : (Fin p → E) × (Fin p → E) := (fun i ↦ s.1 i, fun j ↦ s.2 j)
  let N := compressionSpan K E t
  refine ⟨N, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, ?_,
    compression_kernels U V N hq ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Submodule.mul_mem_mul (s.1 i).property (s.2 j).property
  · intro φ hφ
    apply lt_of_not_ge
    intro hr
    apply hs φ hr
    intro i j
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _
      (Submodule.subset_span (Set.mem_range_self (i, j)))

end

end Thresholds
