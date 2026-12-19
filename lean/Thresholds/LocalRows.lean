import Thresholds.Choices

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Sided

open Thresholds.Clean Thresholds.Geo

variable {m s : ℕ} {X I : Type*}

def overlaps (r u : Fin s ↪ Fin m) : Prop := ∃ i j, r i = u j

def rowEvent (B : Set (Fin s → X)) (r : Fin s ↪ Fin m) : Set (Fin m → X) :=
  {z | (fun i => z (r i)) ∈ B}

private def splitRows (X : Type*) (r : Fin s ↪ Fin m) :
    (Fin m → X) ≃ (Fin s → X) × (↥(Set.range r)ᶜ → X) := by
  classical
  let e : Fin s ⊕ ↥(Set.range r)ᶜ ≃ Fin m :=
    (Equiv.sumCongr (Equiv.ofInjective r r.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl _)
  exact (Equiv.arrowCongr e.symm (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

variable [Finite X] [Nonempty X]

theorem row_prob (B : Set (Fin s → X)) (r : Fin s ↪ Fin m) :
    prob (rowEvent B r) = prob B := by
  change prob (splitRows X r ⁻¹' (Prod.fst ⁻¹' B)) = prob B
  rw [prob_equiv, prob_fst]

/-- The other rows may overlap one another. They all lie in the second factor. -/
theorem row_indep (B : Set (Fin s → X)) (r : Fin s ↪ Fin m)
    (u : I → (Fin s ↪ Fin m)) (J : Finset I) (h : ∀ j ∈ J, ¬ overlaps r (u j)) :
    prob (rowEvent B r ∩ {z | ∀ j ∈ J, z ∉ rowEvent B (u j)}) =
      prob (rowEvent B r) * prob {z | ∀ j ∈ J, z ∉ rowEvent B (u j)} := by
  have hout (j : I) (hj : j ∈ J) (i : Fin s) : u j i ∈ (Set.range r)ᶜ := by
    rintro ⟨k, he⟩
    exact h j hj ⟨k, i, he⟩
  let C : Set (↥(Set.range r)ᶜ → X) :=
    {w | ∀ j, ∀ hj : j ∈ J, (fun i => w ⟨u j i, hout j hj i⟩) ∉ B}
  have he : {z | ∀ j ∈ J, z ∉ rowEvent B (u j)} = splitRows X r ⁻¹' (Prod.snd ⁻¹' C) := rfl
  rw [he, row_prob, prob_equiv, prob_snd]
  change prob (splitRows X r ⁻¹' (B ×ˢ C)) = prob B * prob C
  rw [prob_equiv, prob, prob, prob, Set.ncard_prod, Nat.card_prod,
    Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

end Thresholds.Sided
end
