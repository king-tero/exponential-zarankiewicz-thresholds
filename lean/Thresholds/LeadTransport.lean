import Thresholds.LeadDefs

/-! Transport of leading forms through terminal specialization and scalar extension. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo
open MvPolynomial Thresholds.Clean

variable {K : Type*} [Field K] {R w B d : ℕ}

/-- A substitution of homogeneous forms for the variables preserves weighted
degree if each image has the weight assigned to its variable. -/
private theorem homogeneous_subst {σ τ : Type*} {v : σ → ℕ} {u : τ → ℕ}
    (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (hφ : ∀ i, (φ (X i)).IsWeightedHomogeneous u (v i))
    {f : MvPolynomial σ K} (hf : f.IsWeightedHomogeneous v d) :
    (φ f).IsWeightedHomogeneous u d := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add p q _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial m r hm =>
    rw [monomial_eq, map_mul, algHom_C, algebraMap_eq, ← hm, Finsupp.weight_apply,
      Finsupp.sum, Finsupp.prod, map_prod]
    apply IsWeightedHomogeneous.C_mul
    apply IsWeightedHomogeneous.prod
    intro i _
    rw [map_pow]
    exact (hφ i).pow _

theorem embed_homogeneous {g : Poly K R B} (hg : g.IsWeightedHomogeneous (baseWt R B) d) :
    (rename (embed R w B) g).IsWeightedHomogeneous (fibreWt R w B) d := by
  refine homogeneous_subst _ (fun i => ?_) hg
  rw [rename_X, ← fibre_embed (w := w) i]
  exact isWeightedHomogeneous_X _ _ _

theorem lead_homogeneous (f : Poly K (R+w) B) :
    (lead K R w B d f).IsWeightedHomogeneous (baseWt R B) d := by
  refine homogeneous_subst (dropE K R w B) ?_
    (weightedHomogeneousComponent_isWeightedHomogeneous (w := fibreWt R w B) d f)
  rintro (i | j)
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [dropE, fibreWt, baseWt] using
        isWeightedHomogeneous_X K (baseWt R B) (Sum.inl j)
    · simpa [dropE, fibreWt] using isWeightedHomogeneous_zero K (baseWt R B) 0
  · simpa [dropE, fibreWt, baseWt] using
      isWeightedHomogeneous_X K (baseWt R B) (Sum.inr j)

theorem lead_degree (f : Poly K (R+w) B) :
    (lead K R w B d f).totalDegree ≤ d / 2 := by
  rw [totalDegree, Finset.sup_le_iff]
  intro m hm
  have he := lead_homogeneous (d := d) f (mem_support_iff.mp hm)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2), ← he]
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
  rcases i with i | i <;> simp [baseWt]

variable {L : Type*} [Field L]

theorem dropE_map (φ : K →+* L) (f : Poly K (R+w) B) :
    map φ (dropE K R w B f) = dropE L R w B (map φ f) := by
  have he : (map φ).comp (dropE K R w B).toRingHom =
      (dropE L R w B).toRingHom.comp (map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [dropE]
    · rintro (i | j)
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [dropE]
      · simp [dropE]
  exact DFunLike.congr_fun he f

/-- Coefficient extension commutes with extraction of the leading form,
including when the component becomes zero after terminal specialization. -/
theorem lead_map (φ : K →+* L) (f : Poly K (R+w) B) :
    map φ (lead K R w B d f) = lead L R w B d (map φ f) := by
  have h : map φ (weightedHomogeneousComponent (fibreWt R w B) d f) =
      weightedHomogeneousComponent (fibreWt R w B) d (map φ f) := by
    apply MvPolynomial.ext
    intro m
    simp only [coeff_map, coeff_weightedHomogeneousComponent, apply_ite φ, map_zero]
  simp only [lead, LinearMap.comp_apply, AlgHom.toLinearMap_apply, dropE_map, h]

end Thresholds.Geo
