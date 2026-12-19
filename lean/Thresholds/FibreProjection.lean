import Thresholds.FilteredFinite
import Thresholds.LeadTransport
import Thresholds.LeadSpaces
import Thresholds.LeadCoords
import Thresholds.CoordSlices
import Thresholds.CoordSplit

/-! Projection from an affine component to the terminal coordinates by finite
generation over the remaining equations and a short list of extra slices. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo

open MvPolynomial Thresholds.Clean

variable {K L ι τ : Type*} [Field K] [Field L] {B R w k d : ℕ}

theorem embedded_or_terminal (i : Block (R+w) B) :
    (∃ j, i = embed R w B j) ∨ (∃ j, i = terminal R w B j) := by
  rcases i with i | i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Or.inl ⟨.inl j, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  · exact Or.inl ⟨.inr i, rfl⟩

theorem base_pos (i : Block R B) : 0 < baseWt R B i := by
  cases i <;> norm_num [baseWt]

theorem base_dvd (i : Block R B) : baseWt R B i ∣ 6 := by
  cases i <;> norm_num [baseWt]

def fits (R w B d : ℕ) (f : Poly K (R+w) B) : Prop :=
  weightedTotalDegree (fibreWt R w B) f ≤ d ∧
    rename (embed R w B) (lead K R w B d f) =
      weightedHomogeneousComponent (fibreWt R w B) d f

theorem fits_map (φ : K →+* L) {f : Poly K (R+w) B} (h : fits R w B d f) :
    fits R w B d (map φ f) := by
  refine ⟨(wdeg_map φ _ _).le.trans h.1, ?_⟩
  rw [← lead_map, ← map_rename, h.2]
  apply MvPolynomial.ext
  intro m
  simp only [coeff_map, coeff_weightedHomogeneousComponent, apply_ite φ, map_zero]


theorem lead_embedded {g : Poly K R B} (hg : g.IsWeightedHomogeneous (baseWt R B) d) :
    lead K R w B d (rename (embed R w B) g) = g := by
  have h : (dropE K R w B).comp (rename (embed R w B)) = AlgHom.id K (Poly K R B) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, rename_X, dropE_embed]
    rfl
  rw [lead, LinearMap.comp_apply, (embed_homogeneous hg).weightedHomogeneousComponent_same,
    AlgHom.toLinearMap_apply, ← AlgHom.comp_apply, h, AlgHom.id_apply]

theorem fits_embedded {g : Poly K R B} (hg : g.IsWeightedHomogeneous (baseWt R B) d) :
    fits R w B d (rename (embed R w B) g) := by
  constructor
  · unfold weightedTotalDegree
    exact Finset.sup_le fun m hm =>
      (embed_homogeneous hg (mem_support_iff.mp hm)).le
  · rw [lead_embedded hg, (embed_homogeneous hg).weightedHomogeneousComponent_same]

def leadIdeal (R w B : ℕ) (d : ι → ℕ) (f : ι → Poly K (R+w) B) : Ideal (Poly K R B) :=
  Ideal.span (Set.range fun i => lead K R w B (d i) (f i))

theorem lead_cone (d : ι → ℕ) (f : ι → Poly K (R+w) B) :
    ∀ x ∈ zeroLocus K (leadIdeal R w B d f), ∀ t : K,
      (fun i => t ^ baseWt R B i * x i) ∈ zeroLocus K (leadIdeal R w B d f) := by
  simp only [leadIdeal, zeroLocus_span, Set.mem_ofPred_eq, Set.forall_mem_range, aeval_eq_eval]
  intro x hx t i
  rw [eval_weighted (lead_homogeneous _), hx i, mul_zero]


variable [Fintype ι]

private theorem sliced_finite {D : Type*} [CommRing D] [Algebra K D]
    (d : ι → ℕ) (f : ι → Poly K (R+w) B)
    (hd : ∀ i, 0 < d i) (hf : ∀ i, fits R w B (d i) (f i))
    (φ : Poly K (R+w) B →ₐ[K] D) (hs : Function.Surjective φ) (A : Subalgebra K D)
    (he : ∀ i, φ (X (terminal R w B i)) ∈ A) (ha : ∀ i, φ (f i) ∈ A)
    (hr : ∀ i, X i ∈ (leadIdeal R w B d f).radical) :
    Module.Finite A D := by
  refine filtered_finite (fibreWt R w B) d f hd (fun i => (hf i).1) φ hs A ?_ ha ?_
  · intro i hi
    rcases embedded_or_terminal i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [fibre_embed] at hi
      exact ((base_pos j).ne' hi).elim
    · exact he j
  · intro i hi
    rcases embedded_or_terminal i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · let ψ := rename (R := K) (embed R w B)
      have hmap := Ideal.map_radical_le ψ (Ideal.mem_map_of_mem ψ (hr j))
      rw [show ψ (X j) = X (embed R w B j) by exact rename_X _ _] at hmap
      refine Ideal.radical_mono ?_ hmap
      rw [leadIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨l, (hf l).2.symm⟩
    · rw [fibre_terminal] at hi
      exact (lt_irrefl _ hi).elim


omit [Fintype ι] in
theorem leadIdeal_sum (d : ι → ℕ) (f : ι → Poly K (R+w) B)
    (d' : τ → ℕ) (g : τ → Poly K (R+w) B) :
    leadIdeal R w B (Sum.elim d d') (Sum.elim f g) =
      leadIdeal R w B d f ⊔ leadIdeal R w B d' g := by
  unfold leadIdeal
  rw [← Ideal.span_union]
  congr 1
  ext p
  constructor
  · rintro ⟨i | j, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr j, rfl⟩

/-- If the final leading cone has dimension at most k, and only m equations
remain, at least dim(p)-m-k independent terminal coordinates survive. -/
theorem fibre_projection [IsAlgClosed K] [Fintype τ] (d : ι → ℕ) (f : ι → Poly K (R+w) B)
    (hd : ∀ i, 0 < d i) (hf : ∀ i, fits R w B (d i) (f i))
    (hi : ∀ q ∈ (leadIdeal R w B d f).minimalPrimes, dim q ≤ k)
    {p : Ideal (Poly K (R+w) B)} (hp : p.IsPrime)
    (g : τ → Poly K (R+w) B) (hrest : ∀ i, f i ∈ p ∨ f i ∈ Set.range g) :
    indepOn p (terminal R w B) (dim p - (Fintype.card τ + k)) := by
  obtain ⟨b, hb, hr⟩ := extra_slices base_dvd (by decide) hi (lead_cone d f)
  let a := fun j => rename (embed R w B) (b j)
  have hlead : leadIdeal R w B (fun _ : Fin k => 6) a = Ideal.span (Set.range b) := by
    unfold leadIdeal
    have hfun : (fun i => lead K R w B 6 (a i)) = b := funext fun i => lead_embedded (hb i)
    rw [hfun]

  let D := Poly K (R+w) B ⧸ p
  let φ := Ideal.Quotient.mkₐ K p
  let e := fun j => φ (X (terminal R w B j))
  let z := fun i => φ (Sum.elim g a i)
  let A : Subalgebra K D := Algebra.adjoin K (Set.range e ∪ Set.range z)
  have he (j) : e j ∈ A := Algebra.subset_adjoin (Or.inl (Set.mem_range_self j))
  have hz (i) : z i ∈ A := Algebra.subset_adjoin (Or.inr (Set.mem_range_self i))
  have hmem (i) : φ (Sum.elim f a i) ∈ A := by
    rcases i with i | i
    · rcases hrest i with h | ⟨j, hj⟩
      · have hh : φ (f i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
        rw [Sum.elim_inl, hh]
        exact zero_mem A
      · rw [Sum.elim_inl, ← hj]
        exact hz (.inl j)
    · exact hz (.inr i)
  have hdim : Module.Finite A D := by
    apply sliced_finite (R := R) (w := w) (B := B) (Sum.elim d (fun _ : Fin k => 6))
      (Sum.elim f a) _ _ φ (Ideal.Quotient.mkₐ_surjective K p) A he hmem
    · rw [leadIdeal_sum, hlead]
      exact hr
    · exact fun i => Sum.rec (motive := fun j => 0 < Sum.elim d (fun _ : Fin k => 6) j)
        hd (fun _ => (by decide : 0 < 6)) i
    · rintro (i|j)
      · exact hf i
      · exact fits_embedded (hb j)
  have hInt : Algebra.IsIntegral A D := Algebra.IsIntegral.of_finite A D
  obtain ⟨y, hy⟩ := coords hp
  have h := independent_block e z hy hInt
  rw [Fintype.card_sum, Fintype.card_fin] at h
  exact h

end Thresholds.Geo

