import Thresholds.MultiDefs

/-! Reordering the labelled parts of a complete multipartite hypergraph. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Multi

open Classical Partite

variable {r n a : ℕ} {X : Type*}

/-- The old apex stays inside the left summand, and the new apex takes part zero. -/
private def relabel (u : Fin (r+1) → ℕ) (a : ℕ) :
    V (tail u) a ⊕ Fin (u 0) ≃ V u a where
  toFun
    | .inl (.inl ⟨i, x⟩) => .inl ⟨i.succ, x⟩
    | .inl (.inr j) => .inr j
    | .inr x => .inl ⟨0, x⟩
  invFun
    | .inl ⟨i, x⟩ =>
      Fin.cases (motive := fun i => Fin (u i) → V (tail u) a ⊕ Fin (u 0))
        Sum.inr (fun k y => .inl (.inl ⟨k, y⟩)) i x
    | .inr j => .inl (.inr j)
  left_inv := by rintro ((⟨i, x⟩ | j) | x) <;> rfl
  right_inv := by
    rintro (⟨i, x⟩ | j)
    · cases i using Fin.cases <;> rfl
    · rfl

private def adjoin (e : Finset X) (j : Fin a) : Finset (X ⊕ Fin a) :=
  insert (Sum.inr j) (e.map Function.Embedding.inl)

private theorem mem_adjoin_left (e : Finset X) (j : Fin a) (x : X) :
    Sum.inl x ∈ adjoin e j ↔ x ∈ e := by
  simp [adjoin, Finset.mem_map]

private theorem mem_adjoin_right (e : Finset X) (j k : Fin a) :
    Sum.inr k ∈ adjoin e j ↔ k = j := by
  simp [adjoin, Finset.mem_map]

private theorem mem_box {u : Fin r → ℕ} {D : Finset (V u a)} :
    D ∈ box u a ↔ ∃ (t : ∀ i, Fin (u i)) (j : Fin a), adjoin (transversal t) j = D := by
  rw [box, mem_extend]
  constructor
  · rintro ⟨e, he, j, rfl⟩
    simp only [Partite.complete, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨t, rfl⟩ := he
    exact ⟨t, j, rfl⟩
  · rintro ⟨t, j, rfl⟩
    exact ⟨_, transversal_mem t, j, rfl⟩

private theorem relabel_edge (u : Fin (r+1) → ℕ) (t : ∀ i, Fin (u i)) (j : Fin a) :
    (adjoin (adjoin (transversal (u := tail u) (fun i => t i.succ)) j) (t 0)).map
      (relabel u a).toEmbedding = adjoin (transversal t) j := by
  ext z
  obtain ⟨z, rfl⟩ := (relabel u a).surjective z
  rw [← Equiv.coe_toEmbedding, Finset.mem_map']
  rcases z with ((⟨i, x⟩ | y) | x) <;>
    simp only [Equiv.coe_toEmbedding, relabel, Equiv.coe_fn_mk,
      mem_adjoin_left, mem_adjoin_right]
  · exact (mem_transversal (u := tail u) (fun i => t i.succ) i x).trans
      (mem_transversal t i.succ x).symm
  · exact eq_comm.trans (mem_transversal t 0 x).symm

theorem peel (u : Fin (r+1) → ℕ) (a : ℕ) (H : App.Host n) :
    count (box u a) H = count (extend (box (tail u) a) (u 0)) H := by
  unfold count
  apply Set.ncard_congr'
  refine Equiv.subtypeEquiv ((relabel u a).symm.embeddingCongr (Equiv.refl _)) ?_
  intro f
  change hit (box u a) H f ↔
    hit (extend (box (tail u) a) (u 0)) H ((relabel u a).toEmbedding.trans f)
  constructor
  · intro h D hD
    obtain ⟨B, hB, k, rfl⟩ := mem_extend.mp hD
    obtain ⟨t, j, rfl⟩ := mem_box.mp hB
    let s := Fin.cons (α := fun i => Fin (u i)) k t
    rw [← Finset.map_map]
    exact h _ (mem_box.mpr ⟨s, j, (relabel_edge u s j).symm⟩)
  · intro h D hD
    obtain ⟨t, j, rfl⟩ := mem_box.mp hD
    let v : ∀ i, Fin (tail u i) := fun i => t i.succ
    have hm : adjoin (adjoin (transversal v) j) (t 0) ∈
        extend (box (tail u) a) (u 0) :=
      mem_extend.mpr ⟨_, mem_box.mpr ⟨v, j, rfl⟩, t 0, rfl⟩
    have hh := h _ hm
    rw [← Finset.map_map, relabel_edge] at hh
    exact hh

end Thresholds.Multi
end
