import Thresholds.AppPaint

/-! Uniform independent colours on distinct coordinates and on images of edges. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Thresholds.Clean Thresholds.Geo

theorem product_prob {Y I K : Type*} [Finite Y] [Fintype I] [Fintype K] [Nonempty K]
    (f : I → Y) (hf : Function.Injective f) (C : Set K) :
    prob {g : Y → K | ∀ i, g (f i) ∈ C} = ((C.ncard : ℝ) / Fintype.card K)^Fintype.card I := by
  classical
  let e : I ⊕ ↥(Set.range f)ᶜ ≃ Y :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  let split : (Y → K) ≃ (I → K) × (↥(Set.range f)ᶜ → K) :=
    (Equiv.arrowCongr e.symm (Equiv.refl K)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let A := {g : I → K | ∀ i, g i ∈ C}
  have a : A ≃ (I → C) := Equiv.subtypePiEquivPi
  change prob (split ⁻¹' (Prod.fst ⁻¹' A)) = _
  rw [prob_equiv, prob_fst, prob, ← Nat.card_coe_set_eq, Nat.card_congr a,
    Nat.card_fun, Nat.card_fun, Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := I),
    Nat.card_eq_fintype_card (α := K), Nat.cast_pow, Nat.cast_pow, div_pow]

theorem image_prob {K : Type*} [Fintype K] [Nonempty K] {v n : ℕ}
    (J : Finset (Finset (Fin v))) (a : Fin v ↪ Fin n) (C : Set K) :
    prob {g : Finset (Fin n) → K | ∀ e ∈ J, g (e.map a) ∈ C} =
      ((C.ncard : ℝ) / Fintype.card K)^J.card := by
  simpa only [Subtype.forall, Fintype.card_coe] using
    product_prob (fun e : J => e.val.map a)
      ((Finset.map_injective a).comp Subtype.val_injective) C

end Thresholds.App
