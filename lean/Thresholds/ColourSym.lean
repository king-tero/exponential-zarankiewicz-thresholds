import Thresholds.ColourDefs

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Colour

open Module Thresholds.Clean Thresholds.Geo

variable {K X H : Type*} [Field K] [AddCommGroup H] [Module K H] {d S : ℕ}

private theorem edge_mem (v : X → Dual K H) {e : Finset X} (he : e.card = d) :
    edgeProduct K v e ∈ symPiece K (Dual K H) d := by
  let b := (Finset.equivFinOfCardEq he).symm
  apply Submodule.subset_span
  refine ⟨fun i => v (b i), ?_⟩
  unfold edgeProduct
  rw [← Finset.prod_attach e]
  exact Fintype.prod_equiv b _ (fun x : e => SymmetricAlgebra.ι K (Dual K H) (v x)) (fun _ => rfl)

/-- Evaluate the symmetric functional on d-sets and extend by zero to all other sets. -/
def paint (v : X → Dual K H) (G : Paint K H d) (e : Finset X) : K :=
  if h : e.card = d then G ⟨edgeProduct K v e, edge_mem v h⟩ else 0

private theorem paint_insert [DecidableEq X] (v : X → Dual K H) (G : Paint K H d)
    {e : Finset X} {y : X} (hy : y ∉ e) (he : e.card + 1 = d) :
    paint v G (insert y e) = G (symInsert K v e he (v y)) := by
  rw [paint, dite_eq_left ((Finset.card_insert_of_notMem hy).trans he)]
  congr 1
  apply Subtype.ext
  change edgeProduct K v (insert y e) = edgeProduct K v e * SymmetricAlgebra.ι K _ (v y)
  rw [edgeProduct, Finset.prod_insert hy, mul_comm]
  rfl

theorem prob_shifted [Fintype K] {Y Z : Type*} [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Y] [FiniteDimensional K Z]
    (L : Y →ₗ[K] Z) (c : Z) (B : Set Z) {m : ℕ} (hm : finrank K (Z ⧸ L.range) ≤ m) :
    prob {G | L G - c ∈ B} ≤ (Fintype.card K : ℝ) ^ m * prob B := by
  let : Finite Y := Module.finite_of_finite K
  let : Finite Z := Module.finite_of_finite K
  have hy : (0 : ℝ) < Nat.card Y := by exact_mod_cast Nat.card_pos
  have hz : (0 : ℝ) < Nat.card Z := by exact_mod_cast Nat.card_pos
  rw [prob, prob, ← mul_div_assoc, div_le_div_iff₀ hy hz,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq B]
  exact_mod_cast shifted_event_count L c B hm

/-- The prescribed colors translate the specialization, and passing through
the double dual preserves the uniform probability of every event. -/
theorem specialize [Fintype K] [FiniteDimensional K H] [DecidableEq X]
    {v : X → Dual K H} {E : Fin S → Finset X} (hd : 1 ≤ d)
    (hinj : Function.Injective E) (hcard : ∀ i, (E i).card = d-1)
    (hq : d-1 ≤ Fintype.card K) (hli : EdgeIndependent K v E)
    (one : H) (hone : ∀ y, v y one = 1) (γ : Fin S → K) :
    ∃ Φ : Paint K H d → Fin S → H,
      (∀ G i y, y ∉ E i → v y (Φ G i) = paint v G (insert y (E i)) - γ i) ∧
      ∀ B : Set (Fin S → H), prob (Φ ⁻¹' B) ≤ (Fintype.card K : ℝ) ^ ((d-1)*S^2) * prob B := by
  let A := symSpecialize K v E hd hcard
  let e : (Fin S → Dual K (Dual K H)) ≃ₗ[K] (Fin S → H) :=
    LinearEquiv.piCongrRight fun _ => (Module.evalEquiv K H).symm
  let f := Module.evalEquiv K H one
  let c := fun i => γ i • f
  refine ⟨fun G => e (A G - c), ?_, ?_⟩
  · intro G i y hy
    change v y ((Module.evalEquiv K H).symm ((A G - c) i)) = _
    rw [Module.apply_evalEquiv_symm_apply, paint_insert v G hy (by rw [hcard]; omega)]
    exact symmetric_subtract_constants E hd hcard f (v := v) hone γ G i y
  · intro B
    have hσ : (edgeUnion E).card ≤ S * (d-1) := by
      simpa [edgeUnion] using Finset.card_biUnion_le_card_mul Finset.univ E (d-1) (fun i _ => (hcard i).le)
    have hm : finrank K ((Fin S → Dual K (Dual K H)) ⧸ A.range) ≤ (d-1)*S^2 := by
      refine (symmetric_codim hd hinj hcard hq hli).trans ?_
      exact (Nat.mul_le_mul_left S hσ).trans_eq (by ring)
    rw [← prob_equiv e.toEquiv B]
    exact prob_shifted A c (e.toEquiv ⁻¹' B) hm

end Thresholds.Colour
end
