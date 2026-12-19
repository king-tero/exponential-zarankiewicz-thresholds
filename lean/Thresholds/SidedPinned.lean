import Thresholds.SidedTuples

/-! Counting placements with one prescribed image. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Sided

theorem fix_card {s m : ℕ} (i : Fin s) (x : Fin m) :
    {r : Fin s ↪ Fin m | r i = x}.ncard ≤ m^(s-1) := by
  cases s with
  | zero => exact Fin.elim0 i
  | succ s =>
    let tail (r : Fin (s+1) ↪ Fin m) (j : Fin s) := r (i.succAbove j)
    have hi : Set.InjOn tail {r : Fin (s+1) ↪ Fin m | r i = x} := by
      intro r hr t ht he
      refine Function.Embedding.ext fun j => ?_
      by_cases h : j = i
      · subst j
        exact Eq.trans hr (Eq.symm ht)
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
      exact congrFun he k
    have h := Set.ncard_le_ncard_of_injOn tail (fun _ _ => Set.mem_univ _) hi
    rw [Set.ncard_univ, Nat.card_fun, Nat.card_fin, Nat.card_fin] at h
    exact h

theorem pinned_card {I : Type} [Fintype I] {u v : I → ℕ} {s m : ℕ}
    (F : Fin s ↪ Tuple u) (e : Tuple v ≃ Fin m) (i : Fin s) (x : Fin m) :
    {r : Fin s ↪ Fin m | r ∈ placements F e ∧ r i = x}.ncard ≤ ∏ j, v j^(u j-1) := by
  let P (j : I) := {g : Fin (u j) ↪ Fin (v j) | g (F i j) = e.symm x j}
  let place (f : ∀ j, ↥(P j)) :=
    F.trans ((tupleMap (fun j => (f j).val)).trans e.toEmbedding)
  have hsub : {r : Fin s ↪ Fin m | r ∈ placements F e ∧ r i = x} ⊆ place '' Set.univ := by
    rintro _ ⟨⟨f, rfl⟩, h⟩
    have ht : tupleMap f (F i) = e.symm x := e.eq_symm_apply.mpr h
    exact ⟨fun j => ⟨f j, congrFun ht j⟩, Set.mem_univ _, rfl⟩
  refine (Set.ncard_le_ncard hsub).trans ((Set.ncard_image_le Set.finite_univ).trans ?_)
  rw [Set.ncard_univ, Nat.card_pi]
  refine Finset.prod_le_prod fun j _ => ?_
  rw [Nat.card_coe_set_eq]
  exact fix_card (F i j) (e.symm x j)

end Thresholds.Sided
