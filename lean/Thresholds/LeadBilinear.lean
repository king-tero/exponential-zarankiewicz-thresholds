import Thresholds.LeadCoords
import Thresholds.LeadTransport
import Thresholds.LeadChance

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo
open MvPolynomial Thresholds.Clean

variable {L : Type*} [Field L] {R B u : ℕ} {p : Ideal (Poly L R B)}

private theorem mixed_lift (K : Type*) [Field K] (w : ℕ) (i : Fin R) (j : Fin B) :
    ∃ f : polyC K (R+w) B, lead K R w B 5 f.val = X (.inl i) * X (.inr j) := by
  have hx : X (embed R w B (.inl i)) ∈ firstAffine K (R+w) B :=
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨Fin.castAdd w i, rfl⟩)
  have hy : X (embed R w B (.inr j)) ∈ allAffine K (R+w) B :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
  have hh := (isWeightedHomogeneous_X K (fibreWt R w B) (embed R w B (.inl i))).mul
    (isWeightedHomogeneous_X K (fibreWt R w B) (embed R w B (.inr j)))
  rw [fibre_embed, fibre_embed] at hh
  have he : IsWeightedHomogeneous (fibreWt R w B)
      (X (embed R w B (.inl i)) * X (embed R w B (.inr j)) : Poly K (R+w) B) 5 := hh
  refine ⟨⟨_, Submodule.mul_mem_mul hx hy⟩, ?_⟩
  change lead K R w B 5 (X (embed R w B (.inl i)) * X (embed R w B (.inr j))) = _
  rw [lead, LinearMap.comp_apply, he.weightedHomogeneousComponent_same,
    AlgHom.toLinearMap_apply, map_mul, dropE_embed, dropE_embed]

theorem bilinear_bound (K : Type*) [Field K] [Fintype K] [Algebra K L] (w : ℕ)
    (hp : p.IsPrime) (hi : indepOn p Sum.inr u) (hz : ∃ i : Fin R, (X (.inl i)) ∉ p) :
    Clean.prob {f : polyC K (R+w) B | map (algebraMap K L) (lead K R w B 5 f.val) ∈ p} ≤
      (Fintype.card K : ℝ) ^ (-(u : ℝ)) := by
  let F : polyC K (R+w) B →ₗ[K] (Poly L R B ⧸ p) :=
    ((Ideal.Quotient.mkₐ K p).toLinearMap.comp (mapAlgHom (Algebra.ofId K L)).toLinearMap).comp
      ((lead K R w B 5).domRestrict (polyC K (R+w) B))
  have he : {f : polyC K (R+w) B | map (algebraMap K L) (lead K R w B 5 f.val) ∈ p} =
      {f | F f = 0} := by
    ext f
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  rw [he]
  apply restriction_lower (L := L) F 0
  obtain ⟨i, hiX⟩ := hz
  obtain ⟨c, hc⟩ := hi
  let z := Ideal.Quotient.mk p (X (.inl i))
  have hne : z ≠ 0 := fun h => hiX (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let b := fun j => z * Ideal.Quotient.mk p (X (.inr (c j)))
  have hb : LinearIndependent L b :=
    hc.linearIndependent.map' (LinearMap.mulLeft L z)
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hne))
  have hsub : Set.range b ⊆ Set.range F := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨f, hf⟩ := mixed_lift K w i (c j)
    refine ⟨f, ?_⟩
    change Ideal.Quotient.mk p (map (algebraMap K L) (lead K R w B 5 f.val)) = _
    rw [hf, map_mul, map_X, map_X, map_mul]
  have := restriction_finite (L := L) F
  have h := Submodule.finrank_mono (Submodule.span_mono (R := L) hsub)
  rw [finrank_span_eq_card hb, Fintype.card_fin] at h
  exact Nat.cast_le.mpr h

end Thresholds.Geo
end
