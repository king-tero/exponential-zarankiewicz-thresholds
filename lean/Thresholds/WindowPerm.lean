import Thresholds.MultiShape

/-! Relabelling the base parts of a complete multipartite box. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi

open Classical Partite

variable {r n : ℕ}

private def permuteParts (u : Fin r → ℕ) (a : ℕ) (σ : Equiv.Perm (Fin r)) :
    V (u ∘ σ) a ≃ V u a :=
  Equiv.sumCongr (Equiv.sigmaCongrLeft (β := fun i => Fin (u i)) σ) (Equiv.refl _)

theorem volume_perm (u : Fin r → ℕ) (a : ℕ) (σ : Equiv.Perm (Fin r)) :
    volume (u ∘ σ) a = volume u a := by
  rw [← vertices, ← vertices]
  exact Nat.card_congr (permuteParts u a σ)

private theorem permute_edges (u : Fin r → ℕ) (a : ℕ) (σ : Equiv.Perm (Fin r)) :
    (box (u ∘ σ) a).map (Finset.mapEmbedding (permuteParts u a σ).toEmbedding).toEmbedding =
      box u a := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro D hD
    obtain ⟨e, he, j, rfl⟩ := mem_extend.mp hD
    simp only [Partite.complete, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨t, rfl⟩ := he
    let : DecidableEq (Σ i, Fin (u i)) := Classical.typeDecidableEq _
    let : DecidableEq (Σ i, Fin ((u ∘ σ) i)) := Classical.typeDecidableEq _
    let p : ∀ i, Fin ((u ∘ σ) i) := fun i => t (σ i)
    refine Finset.mem_map.mpr ⟨_, mem_extend.mpr ⟨_, transversal_mem p, j, rfl⟩, ?_⟩
    change (insert (Sum.inr j) ((transversal p).map Function.Embedding.inl)).map
      (permuteParts u a σ).toEmbedding = _
    rw [Finset.map_insert, Finset.map_map]
    refine congrArg (insert (Sum.inr j)) ?_
    rw [transversal, transversal, Finset.map_map, Finset.map_map]
    nth_rw 2 [← Finset.map_univ_equiv σ]
    rw [Finset.map_map]
    rfl
  · rw [Finset.card_map, box_edges, box_edges, product, product]
    exact le_of_eq (congrArg (fun m => m * a) (Equiv.prod_comp σ u))

theorem count_perm (u : Fin r → ℕ) (a : ℕ) (H : App.Host n) (σ : Equiv.Perm (Fin r)) :
    count (box (u ∘ σ) a) H = count (box u a) H := by
  symm
  unfold count
  apply Set.ncard_congr'
  refine ((permuteParts u a σ).symm.embeddingCongr (Equiv.refl _)).subtypeEquiv ?_
  intro f
  change hit (box u a) H f ↔ hit (box (u ∘ σ) a) H ((permuteParts u a σ).toEmbedding.trans f)
  rw [← permute_edges u a σ, hit, Finset.forall_mem_map]
  refine forall_congr' fun D => forall_congr' fun _ => ?_
  change H ((D.map (permuteParts u a σ).toEmbedding).map f) ↔ _
  rw [Finset.map_map]

end Thresholds.Multi
