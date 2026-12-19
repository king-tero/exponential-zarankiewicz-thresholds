import Thresholds.MultiStar

/-! A transversal disjoint from the centre excludes every complete multipartite cone. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi

private theorem outside_first {a k n : ℕ} (ha : k < a) (g : Fin a → Fin n)
    (hg : Function.Injective g) : ∃ i, k ≤ (g i).val := by
  by_contra! h
  let u : Fin a → Fin k := fun i => ⟨(g i).val, h i⟩
  have hu : Function.Injective u :=
    fun _ _ e => hg (Fin.ext (congrArg (@Fin.val k) e))
  exact ha.not_ge (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective u hu)

theorem star_free {r k t : ℕ} {s : Fin r → ℕ} (hs : ∀ i, k < s i) (ht : k < t) (n : ℕ) :
    ¬ App.containsCone (star n k (r+1)) (Partite.complete s) t := by
  rintro ⟨f, hf⟩
  obtain ⟨j, hj⟩ := outside_first ht (fun j => f (.inr j))
    (fun _ _ h => Sum.inr.inj (f.injective h))
  have pick (i : Fin r) : ∃ x : Fin (s i), k ≤ (f (.inl ⟨i,x⟩)).val :=
    outside_first (hs i) _ (fun _ _ h =>
      sigma_mk_injective (β := fun i => Fin (s i)) (i := i) (Sum.inl.inj (f.injective h)))
  choose x hx using pick
  obtain ⟨y, hy, hsmall⟩ := (hf _ (Partite.transversal_mem x) j).2
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact hj.not_gt hsmall
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
  exact (hx i).not_gt hsmall

end Thresholds.Multi
