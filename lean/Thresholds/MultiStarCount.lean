import Thresholds.MultiStar

/-! Embeddings with the distinguished part inside the centre of the star. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi

private theorem extend_star_count {X : Type*} [Fintype X] {k n d : ℕ} (hk : k ≤ n)
    (F : Finset (Finset X)) (hu : ∀ e ∈ F, e.card = d) (b : ℕ) :
    k.descFactorial b * (n-k).descFactorial (Nat.card X) ≤
      count (extend F b) (star n k (d+1)) := by
  classical
  let pack : Fin (n-k) ⊕ Fin k ≃ Fin n :=
    ((Equiv.sumComm _ _).trans finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le hk))
  let send (v : (Fin b ↪ Fin k) × (X ↪ Fin (n-k))) :=
    (v.2.sumMap v.1).trans pack.toEmbedding
  have hc : (Set.univ : Set ((Fin b ↪ Fin k) × (X ↪ Fin (n-k)))).ncard =
      k.descFactorial b * (n-k).descFactorial (Nat.card X) := by
    simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_embedding_eq, Fintype.card_fin]
  rw [← hc, count]
  refine Set.ncard_le_ncard_of_injOn send ?_ ?_
  · intro v _ D hD
    obtain ⟨e,he,j,rfl⟩ := mem_extend.mp hD
    constructor
    · rw [Finset.card_map, Finset.card_insert_of_notMem (by simp [Finset.mem_map]),
        Finset.card_map, hu e he]
    · refine ⟨send v (Sum.inr j), Finset.mem_map.mpr
        ⟨_, Finset.mem_insert_self _ _, rfl⟩, ?_⟩
      exact (v.1 j).isLt
  · intro v _ w _ hvw
    have hp (x : X ⊕ Fin b) : (v.2.sumMap v.1) x = (w.2.sumMap w.1) x :=
      pack.injective (congrArg (fun z : X ⊕ Fin b ↪ Fin n => z x) hvw)
    exact Prod.ext (Function.Embedding.ext fun j => Sum.inr.inj (hp (Sum.inr j)))
      (Function.Embedding.ext fun x => Sum.inl.inj (hp (Sum.inl x)))

theorem star_count {k n r : ℕ} (hk : k ≤ n) (u : Fin (r+1) → ℕ) (a : ℕ) :
    k.descFactorial (u 0) * (n-k).descFactorial (volume (tail u) a) ≤
      count (box u a) (star n k (r+2)) := by
  rw [peel, ← vertices]
  exact extend_star_count hk _ (box_uniform (tail u) a) (u 0)

end Thresholds.Multi
