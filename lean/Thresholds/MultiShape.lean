import Thresholds.MultiDefs

/-! Vertex coverage, edge count and uniformity of complete multipartite boxes. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi
open Classical Thresholds.Partite

variable {r a : ℕ} {u : Fin r → ℕ}

theorem box_covers (hu : ∀ i, 0 < u i) (ha : 0 < a) : covers (box u a) := by
  let : DecidableEq (Σ i, Fin (u i)) := Classical.typeDecidableEq _
  let t : ∀ i, Fin (u i) := fun i => ⟨0,hu i⟩
  unfold covers box
  rintro (⟨i,x⟩ | j)
  · let f := Function.update t i x
    refine ⟨_, mem_extend.mpr ⟨_, transversal_mem f, ⟨0,ha⟩, rfl⟩, ?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
      ⟨_, (mem_transversal f i x).mpr (Function.update_self _ _ _), rfl⟩)
  · exact ⟨_, mem_extend.mpr ⟨_, transversal_mem t, j, rfl⟩, Finset.mem_insert_self _ _⟩

theorem vertices (u : Fin r → ℕ) (a : ℕ) : Nat.card (V u a) = volume u a := by
  simp only [V, Nat.card_sum, Nat.card_sigma, Nat.card_fin, volume]

/-- The two tags recover both the original edge and the new vertex. -/
private theorem extend_card {X : Type*} (F : Finset (Finset X)) (a : ℕ) :
    (extend F a).card = F.card * a := by
  calc
    _ = (F ×ˢ (Finset.univ : Finset (Fin a))).card := by
      symm
      refine Finset.card_bij (fun z _ => insert (Sum.inr z.2) (z.1.map Function.Embedding.inl))
        ?_ ?_ ?_
      · intro z hz
        exact mem_extend.mpr ⟨_, (Finset.mem_product.mp hz).1, _, rfl⟩
      · rintro ⟨e,i⟩ _ ⟨f,j⟩ _ h
        refine Prod.ext ?_ ?_
        · ext x
          simpa [Finset.mem_map] using Finset.ext_iff.mp h (Sum.inl x)
        · simpa [Finset.mem_map] using Finset.ext_iff.mp h (Sum.inr i)
      · intro D hD
        obtain ⟨e,he,i,rfl⟩ := mem_extend.mp hD
        exact ⟨(e,i), Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩, rfl⟩
    _ = _ := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]

theorem box_edges (u : Fin r → ℕ) (a : ℕ) : (box u a).card = product u a := by
  rw [box, extend_card, complete_card, product]

theorem box_uniform (u : Fin r → ℕ) (a : ℕ) : ∀ f ∈ box u a, f.card = r+1 := by
  let : DecidableEq (Σ i, Fin (u i)) := Classical.typeDecidableEq _
  intro f hf
  obtain ⟨e,he,j,rfl⟩ := mem_extend.mp hf
  rw [Finset.card_insert_of_notMem (by simp [Finset.mem_map]), Finset.card_map,
    complete_uniform u e he, Fintype.card_fin]

end Thresholds.Multi
