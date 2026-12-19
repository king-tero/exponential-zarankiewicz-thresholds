import Thresholds.MultiDefs

/-! Relabelling preserves the edge family and the count of injections.
The absence of a cone is equivalent to the vanishing of the extended count. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi

variable {X : Type*} {n d : ℕ}

section
variable [Finite X]

theorem labelled_count (F : Finset (Finset X)) (H : App.Host n) :
    App.injections (labelled F) H = count F H := by
  let e := Equiv.embeddingCongr (Finite.equivFin X).symm (Equiv.refl (Fin n))
  unfold App.injections count
  refine Set.ncard_congr' (e.subtypeEquiv fun f => ?_)
  change (∀ D ∈ labelled F, H (D.map f)) ↔ ∀ D ∈ F, H (D.map (e f))
  rw [labelled, Finset.forall_mem_map]
  refine forall_congr' fun D => forall_congr' fun _ => ?_
  change H ((D.map (Finite.equivFin X).toEmbedding).map f) ↔ _
  rw [Finset.map_map]
  rfl

theorem labelled_card (F : Finset (Finset X)) : (labelled F).card = F.card :=
  Finset.card_map _

theorem labelled_uniform {F : Finset (Finset X)} (hu : ∀ e ∈ F, e.card = d) :
    ∀ e ∈ labelled F, e.card = d := by
  intro e he
  obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp he
  exact (Finset.card_map _).trans (hu E hE)

end

theorem zero_iff (F : Finset (Finset X)) (b : ℕ) (H : App.Host n) :
    count (extend F b) H = 0 ↔ ¬ App.containsCone H F b := by
  classical
  rw [count, Set.ncard_eq_zero, ← Set.not_nonempty_iff_eq_empty]
  apply not_congr
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun e he j => ?_⟩
    have h := hf _ (mem_extend.mpr ⟨e, he, j, rfl⟩)
    rw [Finset.map_insert, Finset.map_map] at h
    exact h
  · rintro ⟨f, hf⟩
    refine ⟨f, fun D hD => ?_⟩
    obtain ⟨e, he, j, rfl⟩ := mem_extend.mp hD
    rw [Finset.map_insert, Finset.map_map]
    exact hf e he j

end Thresholds.Multi
