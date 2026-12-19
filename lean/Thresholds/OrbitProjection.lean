import Thresholds.LeadCoords
import Thresholds.Jets
import Mathlib.FieldTheory.Finite.Basic

/-! Conjugates of a coordinate projection and independence on each image. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo
open MvPolynomial

variable {L σ τ : Type*} [Field L]

/-- The union of all K-conjugates of the image under the coordinate map e. -/
def orbit (K : Type*) [Field K] [Algebra K L] (p : Ideal (MvPolynomial σ L)) (e : τ → σ) :
    Set (τ → L) :=
  {y | ∃ x : σ → L, x ∈ zeroLocus L p ∧ ∃ g : L ≃ₐ[K] L, y = fun i => g (x (e i))}

/-- Frobenius is surjective on L by algebraic closedness, even if L/K
has positive transcendence degree. -/
theorem orbit_frob (K : Type*) [Field K] [Fintype K] [Algebra K L] [IsAlgClosed L]
    (p : Ideal (MvPolynomial σ L)) (e : τ → σ) :
    ∀ y ∈ orbit K p e, (fun i => (y i) ^ Fintype.card K) ∈ orbit K p e := by
  rintro _ ⟨x, hx, g, rfl⟩
  let F := FiniteField.frobeniusAlgHom K L
  have hb : Function.Bijective F :=
    ⟨F.injective, fun y => IsAlgClosed.exists_pow_nat_eq y Fintype.card_pos⟩
  exact ⟨x, hx, g.trans (AlgEquiv.ofBijective F hb), rfl⟩

/-- The vanishing ideal of a conjugate image is the inverse image under
renaming the variables and applying the inverse automorphism to coefficients. -/
private theorem image_ideal {K : Type*} [Field K] [Algebra K L] [IsAlgClosed L] [Fintype σ]
    {p : Ideal (MvPolynomial σ L)} (hp : p.IsPrime) (e : τ → σ) (g : L ≃ₐ[K] L) :
    vanishingIdeal L ((fun (x : σ → L) i => g (x (e i))) '' zeroLocus L p) =
      p.comap ((rename e).toRingHom.comp (map g.symm.toRingEquiv.toRingHom)) := by
  let φ := g.symm.toRingEquiv.toRingHom
  have he (x : σ → L) (F : MvPolynomial τ L) :
      eval x (rename e (map φ F)) = φ (eval (fun i => g (x (e i))) F) := by
    have h : φ ∘ (fun i => g (x (e i))) = x ∘ e := by
      funext i
      exact g.symm_apply_apply _
    rw [eval_rename, map_eval, h]
  ext F
  rw [Ideal.mem_comap]
  change _ ↔ rename e (map φ F) ∈ p
  conv_rhs => rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := L) p]
  simp only [mem_vanishingIdeal_iff, Set.forall_mem_image, aeval_eq_eval, he,
    map_eq_zero_iff φ φ.injective]

/-- Every orbit point lies on a conjugate image with prime vanishing ideal,
carrying the same independent coordinate family as the original projection. -/
theorem orbit_coords (K : Type*) [Field K] [Algebra K L] [IsAlgClosed L] [Fintype σ]
    {p : Ideal (MvPolynomial σ L)} {e : τ → σ} {u : ℕ}
    (hp : p.IsPrime) (hi : indepOn p e u) :
    ∀ x ∈ orbit K p e, ∃ A ⊆ orbit K p e, x ∈ A ∧ (vanishingIdeal L A).IsPrime ∧
      ∃ c : Fin u → τ, AlgebraicIndependent L (fun i (a : A) => a.val (c i)) := by
  rintro _ ⟨x, hx, g, rfl⟩
  let A := (fun (z : σ → L) i => g (z (e i))) '' zeroLocus L p
  obtain ⟨c, hc⟩ := hi
  refine ⟨A, ?_, ⟨x, hx, rfl⟩, ?_, c, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, g, rfl⟩
  · rw [image_ideal hp e g]
    exact Ideal.comap_isPrime _ _
  · apply (Quad.independent_coordinates_iff A c).mpr
    intro F hF
    have hm : rename c F ∈ vanishingIdeal L A := by
      apply mem_vanishingIdeal_iff.mpr
      intro z hz
      rw [aeval_eq_eval, eval_rename]
      exact hF z hz
    let φ := g.symm.toRingEquiv.toRingHom
    rw [image_ideal hp e g, Ideal.mem_comap] at hm
    change rename e (map φ (rename c F)) ∈ p at hm
    rw [map_rename, rename_rename] at hm
    apply map_injective φ φ.injective
    rw [map_zero]
    apply hc.eq_zero_of_aeval_eq_zero
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    let ψ := Ideal.Quotient.mkₐ L p
    change ψ (rename (e ∘ c) (map φ F)) = 0 at he
    rw [← aeval_X_left_apply (rename (e ∘ c) (map φ F)), aeval_rename, comp_aeval_apply] at he
    exact he

end Thresholds.Geo
