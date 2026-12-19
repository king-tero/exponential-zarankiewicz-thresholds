import Thresholds.LeadCoords
import Thresholds.LeadTransport
import Thresholds.LeadChance
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset

/-! A cubic restriction has at least binom(u+2,3) independent conditions. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo
open MvPolynomial Thresholds.Clean

variable {L : Type*} [Field L] {R B u : ℕ} {p : Ideal (Poly L R B)}

/-- Monomials in first-block coordinates have twice their ordinary degree
as weight and belong to the corresponding power of the first affine space. -/
private theorem first_mono (K : Type*) [Field K] (B : ℕ)
    (c : Fin u → Fin R) (m : Fin u →₀ ℕ) :
    let g : Poly K R B := rename (Sum.inl ∘ c) (monomial m 1)
    g ∈ (firstAffine K R B) ^ m.degree ∧
      g.IsWeightedHomogeneous (baseWt R B) (m.degree * 2) := by
  dsimp only
  induction m using Finsupp.induction with
  | zero =>
    simp only [map_zero, pow_zero, zero_mul, monomial_zero', map_one]
    exact ⟨Submodule.one_le.mp le_rfl, isWeightedHomogeneous_one _ _⟩
  | single_add i k m _ _ ih =>
    rw [map_add, Finsupp.degree_single, monomial_single_add, map_mul, map_pow,
      rename_X, pow_add, add_mul]
    have hX : X (Sum.inl (c i)) ∈ firstAffine K R B :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self (c i)))
    refine ⟨Submodule.mul_mem_mul (Submodule.pow_mem_pow _ hX _) ih.1, ?_⟩
    exact ((isWeightedHomogeneous_X K (baseWt R B) (Sum.inl (c i))).pow k).mul ih.2

/-- Every cubic monomial in the chosen first-block variables is the lead
of an admissible polynomial. -/
private theorem cubic_preimage (K : Type*) [Field K] (B w : ℕ)
    (c : Fin u → Fin R) (m : Fin u →₀ ℕ) (hm : m.degree = 3) :
    ∃ f : polyH K B (Fin.natAdd R : Fin w → Fin (R+w)),
      lead K R w B 6 f.val = rename (Sum.inl ∘ c) (monomial m 1) := by
  let g : Poly K R B := rename (Sum.inl ∘ c) (monomial m 1)
  have hg : g.IsWeightedHomogeneous (baseWt R B) 6 := by
    have h := (first_mono K B c m).2
    rw [hm] at h
    exact h
  have hmem : rename (embed R w B) g ∈ (firstAffine K (R+w) B) ^ 3 := by
    have h := (first_mono K B (Fin.castAdd w ∘ c) m).1
    rw [hm] at h
    unfold g
    rw [rename_rename]
    exact h
  refine ⟨⟨rename (embed R w B) g, Submodule.mem_sup_left (Submodule.mem_sup_right hmem)⟩, ?_⟩
  have he : (dropE K R w B).comp (rename (embed R w B)) = AlgHom.id K (Poly K R B) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, rename_X, dropE_embed]
    rfl
  simp only [lead, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    (embed_homogeneous (w := w) hg).weightedHomogeneousComponent_same]
  exact DFunLike.congr_fun he g

private noncomputable def cubicMap (K : Type*) [Field K] [Algebra K L]
    (p : Ideal (Poly L R B)) (w : ℕ) :
    polyH K B (Fin.natAdd R : Fin w → Fin (R+w)) →ₗ[K] (Poly L R B ⧸ p) :=
  (Ideal.Quotient.mkₐ K p).toLinearMap.comp <|
    (mapAlgHom (Algebra.ofId K L)).toLinearMap.comp <|
      (lead K R w B 6).comp (polyH K B (Fin.natAdd R : Fin w → Fin (R+w))).subtype

private theorem cubic_in_range (K : Type*) [Field K] [Algebra K L] (w : ℕ)
    (c : Fin u → Fin R) (m : Fin u →₀ ℕ) (hm : m.degree = 3) :
    aeval (fun i => Ideal.Quotient.mk p (X (Sum.inl (c i)))) (monomial m (1 : L)) ∈
      Set.range (cubicMap K p w) := by
  obtain ⟨f, hf⟩ := cubic_preimage K B w c m hm
  refine ⟨f, ?_⟩
  let ψ := Ideal.Quotient.mkₐ L p
  change ψ (map (algebraMap K L) (lead K R w B 6 f.val)) = _
  rw [hf, map_rename, map_monomial, map_one,
    ← aeval_X_left_apply (rename _ _), aeval_rename, comp_aeval_apply]
  rfl

/-- The degree-three monomials are indexed by multisets of three variables.
Algebraic independence makes evaluation of the polynomial basis injective. -/
private theorem cubic_rank (K : Type*) [Field K] [Algebra K L] (w : ℕ)
    (hi : indepOn p Sum.inl u) :
    (u + 2).choose 3 ≤ Set.finrank L (Set.range (cubicMap K p w)) := by
  obtain ⟨c, hc⟩ := hi
  let m : Sym (Fin u) 3 → (Fin u →₀ ℕ) := fun s => (Sym.equivNatSum (Fin u) 3 s).val
  have hm : Function.Injective m :=
    Subtype.val_injective.comp (Sym.equivNatSum (Fin u) 3).injective
  let z := fun i => Ideal.Quotient.mk p (X (Sum.inl (c i)))
  let E : MvPolynomial (Fin u) L →ₗ[L] (Poly L R B ⧸ p) := (aeval z).toLinearMap
  have hE : Function.Injective E := algebraicIndependent_iff_injective_aeval.mp hc
  have hlin := ((basisMonomials (Fin u) L).linearIndependent.comp m hm).map'
    E (LinearMap.ker_eq_bot.mpr hE)
  have hfin := restriction_finite (L := L) (cubicMap K p w)
  have he : Fintype.card (Sym (Fin u) 3) = (u + 2).choose 3 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    rfl
  rw [← he, ← finrank_span_eq_card hlin, Set.finrank]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨s, rfl⟩
  exact cubic_in_range K w c (m s) (Sym.equivNatSum (Fin u) 3 s).property

theorem cubic_bound (K : Type*) [Field K] [Fintype K] [Algebra K L] (w : ℕ)
    (hi : indepOn p Sum.inl u) :
    Clean.prob {f : polyH K B (Fin.natAdd R : Fin w → Fin (R+w)) |
      map (algebraMap K L) (lead K R w B 6 f.val) ∈ p} ≤
      (Fintype.card K : ℝ) ^ (-(((u + 2).choose 3 : ℕ) : ℝ)) := by
  simp only [← Ideal.Quotient.eq_zero_iff_mem]
  exact restriction_lower (L := L) (cubicMap K p w) 0 (by exact_mod_cast cubic_rank K w hi)

end Thresholds.Geo
