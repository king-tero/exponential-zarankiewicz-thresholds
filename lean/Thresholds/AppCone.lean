import Thresholds.Applications

/-! Relating simultaneous avoidance to an embedding of F(t) for an arbitrary base. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App

variable {X : Type*} {n d S t k : ℕ}

/-- The base vertices lie on the left, and t new vertices on the right.
Each base edge is extended separately by each new vertex. -/
def containsCone (H : Host n) (F : Finset (Finset X)) (t : ℕ) : Prop :=
  ∃ f : (X ⊕ Fin t) ↪ Fin n, ∀ e ∈ F, ∀ j,
    H (insert (f (.inr j)) (e.map (Function.Embedding.inl.trans f)))

theorem excludes_cone {H : Host n} (h : avoids H d S t)
    (F : Finset (Finset X)) (hc : F.card = S) (hu : ∀ e ∈ F, e.card = d-1) :
    ¬ containsCone H F t := by
  rintro ⟨f,hf⟩
  let a : X ↪ Fin n := Function.Embedding.inl.trans f
  let g := (Finset.equivFinOfCardEq hc).symm
  let E := fun i => (g i).val.map a
  have hi : Function.Injective E :=
    (Finset.map_injective a).comp (Subtype.val_injective.comp g.injective)
  have hm := h E hi (fun i => (Finset.card_map _).trans (hu _ (g i).property))
  let c : Fin t ↪ Fin n := Function.Embedding.inr.trans f
  apply hm.not_ge
  rw [← Nat.card_fin t, ← Set.ncard_range_of_injective c.injective]
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨j,rfl⟩
  refine ⟨?_,fun i => hf _ (g i).property j⟩
  intro i hi'
  obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hi'
  exact Sum.inl_ne_inr (f.injective hx)

theorem ramsey_excludes {k : ℕ} (h : ramseyWitness k n d S t)
    (F : Finset (Finset X)) (hc : F.card = S) (hu : ∀ e ∈ F, e.card = d-1) :
    ∃ χ : Finset (Fin n) → Fin k, ∀ c, ¬ containsCone (fun e => χ e = c) F t := by
  obtain ⟨χ,hχ⟩ := h
  exact ⟨χ,fun c => excludes_cone (hχ c) F hc hu⟩

end Thresholds.App

