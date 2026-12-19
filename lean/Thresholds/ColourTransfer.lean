import Thresholds.ColourDefs

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Colour

variable {X K K' : Type*} {d S L L' n m : ℕ}

theorem fits_embedding [Finite X] [DecidableEq X]
    {χ : Finset X → K} {Y : Set X} (h : fits χ Y d S L)
    (e : Fin m ↪ X) (he : ∀ i, e i ∈ Y) (hL : L ≤ L') :
    fits (fun a => χ (a.map e)) Set.univ d S L' := by
  intro E hi hd _ γ
  have hsub (i) : (↑((E i).map e) : Set X) ⊆ Y := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
    exact he j
  have hb := h (Finset.map e ∘ E) ((Finset.map_injective e).comp hi)
    (fun i => (Finset.card_map e).trans (hd i)) hsub γ
  refine (Set.ncard_le_ncard_of_injOn e ?_ e.injective.injOn).trans (hb.trans hL)
  rintro x ⟨_, hx, hχ⟩
  refine ⟨he x, fun i hmem => hx i ((Finset.mem_map' e).mp hmem), fun i => ?_⟩
  simpa only [Function.comp_apply, Finset.map_insert] using hχ i

theorem fits_possible [Finite X] [DecidableEq X] {χ : Finset X → K} {Y : Set X}
    (h : fits χ Y d S L) : possible K d S L Y.ncard := by
  let : Fintype Y := Fintype.ofFinite _
  let e : Y ≃ Fin Y.ncard :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  exact ⟨_,fits_embedding h (e.symm.toEmbedding.trans (Function.Embedding.subtype _))
    (fun i => (e.symm i).property) le_rfl⟩

theorem possible_mono (h : possible K d S L n) (hm : m ≤ n) (hL : L ≤ L') :
    possible K d S L' m := by
  obtain ⟨_, hχ⟩ := h
  exact ⟨_,fits_embedding hχ (Fin.castLEEmb hm) (fun _ => Set.mem_univ _) hL⟩

theorem possible_change (e : K ≃ K') (h : possible K d S L n) : possible K' d S L n := by
  obtain ⟨χ, hχ⟩ := h
  refine ⟨e ∘ χ, ?_⟩
  intro E hi hd hY γ
  simpa only [Function.comp_apply, e.eq_symm_apply] using hχ E hi hd hY (e.symm ∘ γ)

end Thresholds.Colour
