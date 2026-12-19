import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option warningAsError true

open Module Submodule

namespace Thresholds

private theorem finrank_sup_quotient {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (W U : Submodule K V) :
    finrank K ↥(W ⊔ U) = finrank K W + finrank K (U.map W.mkQ) := by
  have h := (U.map W.mkQ).finrank_quotient_add_finrank
  rw [(W.quotientQuotientEquivQuotientSup U).finrank_eq] at h
  have hw := W.finrank_quotient_add_finrank
  have hu := (W ⊔ U).finrank_quotient_add_finrank
  omega

/-- One choice of quotient coordinates computes the rank gained by every subfamily of `z`
over the fixed span of `u`. -/
theorem quotient_ranks {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype I] {N : ℕ} (u : I → V) (z : Fin N → V) :
    ∃ (A B : ℕ) (v : Fin N → Fin B → K),
      A ≤ Fintype.card I ∧ A + B = Module.finrank K V ∧
      ∀ T : Finset (Fin N),
        Module.finrank K (Submodule.span K (Set.range u ∪ Set.range (fun i : T => z i))) =
          A + Set.finrank K (Set.range (fun i : T => v i)) := by
  let W := span K (Set.range u)
  let e := (finBasis K (V ⧸ W)).equivFun
  refine ⟨finrank K W, finrank K (V ⧸ W), fun i => e (W.mkQ (z i)),
    finrank_range_le_card u, ?_, ?_⟩
  · rw [add_comm, W.finrank_quotient_add_finrank]
  · intro T
    let U := span K (Set.range (fun i : T => z i))
    rw [span_union, finrank_sup_quotient, ← e.finrank_map_eq (U.map W.mkQ)]
    unfold U
    rw [map_span, map_span, ← Set.range_comp, ← Set.range_comp]
    rfl

end Thresholds
