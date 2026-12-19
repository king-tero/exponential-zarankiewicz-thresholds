import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Data.Set.Card

/-! Extracting independent coordinates from one block of a generating family. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo

variable {K D τ ι : Type*} [Field K] [CommRing D] [IsDomain D] [Algebra K D]
    [Fintype τ] [Fintype ι] {u : ℕ} {y : Fin u → D}

/-- A transcendence basis inside the two blocks contains at least u elements,
of which at most the size of the second block can lie in its range. -/
theorem independent_block_of_algebraic (e : τ → D) (z : ι → D)
    (hi : AlgebraicIndependent K y)
    (h : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range e ∪ Set.range z)) D) :
    ∃ c : Fin (u - Fintype.card ι) → τ, AlgebraicIndependent K (fun i ↦ e (c i)) := by
  obtain ⟨B, hB, hb⟩ := isAlgebraic_iff_exists_isTranscendenceBasis_subset.mp h
  have hfin : B.Finite := ((Set.finite_range e).union (Set.finite_range z)).subset hB
  have hub : u ≤ B.ncard := by
    have hh := hi.lift_cardinalMk_le_trdeg
    rw [← hb.cardinalMk_eq_trdeg] at hh
    obtain ⟨g⟩ := Cardinal.lift_mk_le'.mp hh
    have : Finite B := hfin.to_subtype
    simpa only [Nat.card_fin, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective g g.injective
  have hz : (Set.range z).ncard ≤ Fintype.card ι := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
  let T := B \ Set.range z
  let : Fintype T := hfin.sdiff.fintype
  have hsize : Fintype.card (Fin (u - Fintype.card ι)) ≤ Fintype.card T := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card (α := ↥T), Nat.card_coe_set_eq]
    have hsplit := Set.ncard_le_ncard_sdiff_add_ncard B (Set.range z)
    unfold T
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hsize
  have he (i) : (f i).val ∈ Set.range e := (hB (f i).property.1).resolve_right (f i).property.2
  choose c hc using he
  refine ⟨c, ?_⟩
  simp_rw [hc]
  exact hb.1.comp (Set.inclusion (show T ⊆ B from Set.sdiff_subset) ∘ f)
    ((Set.inclusion_injective _).comp f.injective)

/-- Projection to the first block loses at most one independent coordinate
per discarded generator in an integral extension. -/
theorem independent_block (e : τ → D) (z : ι → D) (hi : AlgebraicIndependent K y)
    (h : Algebra.IsIntegral (Algebra.adjoin K (Set.range e ∪ Set.range z)) D) :
    ∃ c : Fin (u - Fintype.card ι) → τ, AlgebraicIndependent K (fun i ↦ e (c i)) :=
  independent_block_of_algebraic e z hi Algebra.IsIntegral.isAlgebraic

end Thresholds.Geo
