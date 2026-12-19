import Thresholds.LeadDefs
import Thresholds.CoordDim
import Mathlib.Data.Finset.Sum

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo

open MvPolynomial Thresholds.Clean

variable {K σ τ : Type*} [Field K] {u v : ℕ}

def indepOn (p : Ideal (MvPolynomial σ K)) (e : τ → σ) (u : ℕ) : Prop :=
  ∃ c : Fin u → τ, AlgebraicIndependent K (fun i => Ideal.Quotient.mk p (X (e (c i))))

section
variable {p q : Ideal (MvPolynomial σ K)} {e : τ → σ}

theorem indepOn_mono (h : p ≤ q) (hi : indepOn q e u) : indepOn p e u := by
  obtain ⟨c, hc⟩ := hi
  exact ⟨c, AlgebraicIndependent.of_comp (Ideal.Quotient.factorₐ K h) hc⟩

theorem indepOn_shrink (h : v ≤ u) (hi : indepOn p e u) : indepOn p e v := by
  obtain ⟨c, hc⟩ := hi
  exact ⟨c ∘ Fin.castLE h, hc.comp _ (Fin.castLE_injective h)⟩

private theorem select_block {c : Fin u → σ}
    (hc : AlgebraicIndependent K (fun i => Ideal.Quotient.mk p (X (c i))))
    (he : Function.Injective e) (s : Finset τ) (hs : ∀ i ∈ s, e i ∈ Set.range c) :
    indepOn p e s.card := by
  let b : Fin s.card → τ := fun i => s.equivFin.symm i
  have hex : ∀ i, ∃ j, c j = e (b i) := fun i => hs _ (s.equivFin.symm i).property
  choose f hf using hex
  have hi : Function.Injective f := by
    intro i j h
    apply s.equivFin.symm.injective
    apply Subtype.ext
    apply he
    exact (hf i).symm.trans ((congrArg c h).trans (hf j))
  refine ⟨b, ?_⟩
  simpa only [Function.comp_def, hf] using hc.comp f hi

end

variable {R B P : ℕ} {p : Ideal (Poly K R B)}

/-- Partition an independent family of maximum size by the block of each coordinate. -/
theorem block_sizes (hp : p.IsPrime) :
    ∃ r b : ℕ, r + b = dim p ∧ r ≤ R ∧ b ≤ B ∧
      indepOn p Sum.inl r ∧ indepOn p Sum.inr b := by
  obtain ⟨c, hc⟩ := coords hp
  have hinj : Function.Injective c := by
    intro i j hij
    exact hc.injective (by rw [hij])
  let s := Finset.univ.image c
  refine ⟨s.toLeft.card, s.toRight.card, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_toLeft_add_card_toRight]
    unfold s
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · simpa using Finset.card_le_univ s.toLeft
  · simpa using Finset.card_le_univ s.toRight
  · apply select_block hc Sum.inl_injective
    intro i hi
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_toLeft.mp hi)
    exact ⟨j, hj⟩
  · apply select_block hc Sum.inr_injective
    intro i hi
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_toRight.mp hi)
    exact ⟨j, hj⟩

theorem lead_split (hp : p.IsPrime) (h : (if R = 0 then u else 2 * u) ≤ dim p) :
    indepOn p Sum.inr u ∨ (R ≠ 0 ∧ indepOn p Sum.inl u) := by
  obtain ⟨r, b, hsum, hr, _, hl, hb⟩ := block_sizes hp
  by_cases hu : u ≤ b
  · exact Or.inl (indepOn_shrink hu hb)
  right
  split at h
  · omega
  · exact ⟨by assumption, indepOn_shrink (by omega) hl⟩

theorem bilinear_coords (hp : p.IsPrime) (hP : P ≤ R) (hB : P ≤ B)
    (h : B + R - P + 1 ≤ dim p) :
    indepOn p Sum.inr (B - P + 1) ∧ ∃ i : Fin R, X (.inl i) ∉ p := by
  obtain ⟨r, b, hsum, hr, hb, hl, ht⟩ := block_sizes hp
  refine ⟨indepOn_shrink (by omega) ht, ?_⟩
  obtain ⟨c, hc⟩ := hl
  let j : Fin r := ⟨0, by omega⟩
  exact ⟨c j, fun hj => hc.ne_zero j (Ideal.Quotient.eq_zero_iff_mem.mpr hj)⟩

end Thresholds.Geo
