import Thresholds.CompressionRecords
import Thresholds.Sampling

/-! Lemma 8. One finite list compresses the products of every pair of subspaces. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds

open Module LinearMap

/-- Avoid all high-rank forms at once, sampling inside the two given subspaces. -/
theorem compression_samples {K E : Type*} [Field K] [Fintype K] [CommRing E] [Algebra K E]
    [FiniteDimensional K E] (U V : Submodule K E) {p : ℕ}
    (hbudget : Fintype.card K ^ finrank K E * (p + 1) < Fintype.card K ^ (p ^ 2)) :
    ∃ s : (Fin p → U) × (Fin p → V),
      ∀ φ : Dual K E, 2 * p ≤ finrank K (range (compressionForm U V φ)) →
        ¬ ∀ i j, compressionForm U V φ (s.1 i) (s.2 j) = 0 := by
  classical
  let : Finite E := Module.finite_of_finite K
  let : Fintype U := Fintype.ofFinite U
  let : Fintype V := Fintype.ofFinite V
  let : Finite (Dual K E) := Module.finite_of_finite K
  let : Fintype (Dual K E) := Fintype.ofFinite _
  let I := {φ : Dual K E // 2 * p ≤ finrank K (range (compressionForm U V φ))}
  have hi : Fintype.card I ≤ Fintype.card K ^ finrank K E := by
    apply (Fintype.card_subtype_le _).trans
    rw [Module.card_eq_pow_finrank (K := K) (V := Dual K E), Subspace.dual_finrank_eq]
  let bad (φ : I) (s : (Fin p → U) × (Fin p → V)) :=
    ∀ i j, compressionForm U V φ.val (s.1 i) (s.2 j) = 0
  have hsmall := (Nat.mul_le_mul_right (p + 1) hi).trans_lt hbudget
  obtain ⟨s, hs⟩ := compression_union bad
    (fun φ ↦ sampling_count (compressionForm U V φ.val) φ.property) hsmall
  exact ⟨s, fun φ hr ↦ hs ⟨φ, hr⟩⟩

/-- Compression in any finite-dimensional commutative algebra when q > l or q ≥ 2p.
Submodule multiplication is the linear span of all products. -/
theorem compression_algebra (K E : Type*) [Field K] [Fintype K] [CommRing E] [Algebra K E]
    [FiniteDimensional K E]
    (hq : finrank K E < Fintype.card K ∨ 2 * compressionSize (finrank K E) ≤ Fintype.card K) :
    let l := finrank K E
    let p := compressionSize l
    ∃ L : Finset (Submodule K E), L.card ≤ Fintype.card K ^ (2 * p * l) ∧
      ∀ U V : Submodule K E, ∃ N ∈ L, N ≤ U * V ∧
        ∃ U₀ V₀ : Submodule K E, U₀ ≤ U ∧ V₀ ≤ V ∧ U₀ * V₀ ≤ N ∧
          finrank K U - finrank K U₀ ≤ 2 * p - 1 ∧ finrank K V - finrank K V₀ ≤ 2 * p - 1 ∧
          (U = V → U₀ = V₀) := by
  let : Finite E := Module.finite_of_finite K
  let : Fintype E := Fintype.ofFinite E
  intro l p
  refine ⟨compressionRecords K E p, compression_records_card p, ?_⟩
  intro U V
  obtain ⟨s, hs⟩ := compression_samples U V (compression_budget Fintype.one_lt_card hq)
  exact compression_record U V hq s hs

/-- Lemma 8 for coordinatewise products on K^l, valid already for q > l.
The list precedes both subspace quantifiers. Both codimensions are at most 2p − 1. -/
theorem compression (K : Type*) [Field K] [Fintype K] (l : ℕ) (hq : l < Fintype.card K) :
    let p := ⌈Real.sqrt ((l : ℝ) + 2)⌉₊
    ∃ L : Finset (Submodule K (Fin l → K)), L.card ≤ Fintype.card K ^ (2 * p * l) ∧
      ∀ U V : Submodule K (Fin l → K), ∃ N ∈ L, N ≤ U * V ∧
        ∃ U₀ V₀ : Submodule K (Fin l → K), U₀ ≤ U ∧ V₀ ≤ V ∧ U₀ * V₀ ≤ N ∧
          finrank K U - finrank K U₀ ≤ 2 * p - 1 ∧ finrank K V - finrank K V₀ ≤ 2 * p - 1 ∧
          (U = V → U₀ = V₀) := by
  have hd : finrank K (Fin l → K) = l := by simp
  simpa only [hd, compressionSize] using
    compression_algebra K (Fin l → K) (Or.inl (hd.trans_lt hq))

end Thresholds
