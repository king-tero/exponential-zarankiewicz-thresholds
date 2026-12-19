import Thresholds.PartDefs

/-! Complete multipartite bases, with one tagged vertex in every part. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Partite

open Classical

variable {I : Type*} [Fintype I] {u : I → ℕ}

def transversal (t : ∀ i, Fin (u i)) : Finset (Σ i, Fin (u i)) :=
  Finset.univ.map ⟨fun i => ⟨i,t i⟩, fun _ _ h => congrArg Sigma.fst h⟩

theorem mem_transversal (t : ∀ i, Fin (u i)) (i : I) (a : Fin (u i)) :
    ⟨i,a⟩ ∈ transversal t ↔ t i = a := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
    have hji : j = i := congrArg Sigma.fst hj
    subst j
    exact sigma_mk_injective (β := fun j => Fin (u j)) (i := i) hj
  · rintro rfl
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

def complete (u : I → ℕ) : Finset (Finset (Σ i, Fin (u i))) :=
  Finset.univ.image (transversal (u := u))

theorem transversal_mem (t : ∀ i, Fin (u i)) : transversal t ∈ complete u :=
  Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩

theorem complete_card (u : I → ℕ) : (complete u).card = ∏ i, u i := by
  have hi : Function.Injective (transversal (u := u)) := by
    intro t r he
    funext i
    apply (mem_transversal t i (r i)).mp
    rw [he, mem_transversal]
  rw [complete, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_pi]
  simp only [Fintype.card_fin]

theorem complete_uniform (u : I → ℕ) :
    ∀ f ∈ complete u, f.card = Fintype.card I := by
  intro f hf
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hf
  rw [transversal, Finset.card_map, Finset.card_univ]

/-- Every colour other than p is confined to a single part. Vertices from
different parts occur together in a transversal, on which the colours are distinct. -/
theorem complete_bounded {u : I → ℕ} {J : ℕ} (hu : ∀ i, 0 < u i) (hle : ∀ i, u i ≤ J) :
    bounded (complete u) (Fintype.card I + 1) J := by
  intro p α hα a ha
  have hinj (e) (he : e ∈ complete u) : Set.InjOn α (↑e : Set (Σ i, Fin (u i))) := by
    have h : e.image α = Finset.univ.erase p := by
      ext b
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, hα e he b]
    apply Finset.card_image_iff.mp
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, complete_uniform u e he, Nat.add_sub_cancel]
  let t : ∀ i, Fin (u i) := fun i => ⟨0,hu i⟩
  obtain ⟨⟨i,x⟩,_,hx⟩ := (hα _ (transversal_mem t) a).mp ha
  let tag : Fin (u i) → (Σ j, Fin (u j)) := fun z => ⟨i,z⟩
  have hsize : (Set.range tag).ncard = u i :=
    (Set.ncard_range_of_injective (show Function.Injective tag from
      sigma_mk_injective (β := fun j => Fin (u j)) (i := i))).trans
      (Nat.card_fin _)
  refine (Set.ncard_le_ncard ?_ (Set.finite_range tag)).trans (hsize.le.trans (hle i))
  rintro ⟨j,y⟩ ⟨_,hy⟩
  by_cases hij : i = j
  · subst j
    exact ⟨y,rfl⟩
  let r := Function.update (Function.update t i x) j y
  have hi : ⟨i,x⟩ ∈ transversal r :=
    (mem_transversal r i x).mpr (by simp [r,hij])
  have hj : ⟨j,y⟩ ∈ transversal r :=
    (mem_transversal r j y).mpr (Function.update_self _ _ _)
  have he := hinj _ (transversal_mem r) hi hj (hx.trans hy.symm)
  exact (hij (congrArg Sigma.fst he)).elim

theorem complete_iff {u : I → ℕ} {J : ℕ} (hu : ∀ i, 0 < u i) :
    bounded (complete u) (Fintype.card I + 1) J ↔ ∀ i, u i ≤ J := by
  refine ⟨?_, complete_bounded hu⟩
  intro hb i
  let f := Fintype.equivFin I
  let a (x : Σ i, Fin (u i)) := Fin.castSucc (f x.1)
  have hc : ∀ e ∈ complete u, ∀ j, j ≠ Fin.last (Fintype.card I) ↔ ∃ x ∈ e, a x = j := by
    intro e he j
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp he
    refine ⟨fun hj => ?_, ?_⟩
    · obtain ⟨k,rfl⟩ := Fin.eq_castSucc_of_ne_last hj
      obtain ⟨l,rfl⟩ := f.surjective k
      exact ⟨⟨l,t l⟩,(mem_transversal _ _ _).mpr rfl,rfl⟩
    · rintro ⟨y,_,rfl⟩
      exact Fin.castSucc_ne_last _
  have h := hb _ a hc (Fin.castSucc (f i)) (Fin.castSucc_ne_last _)
  let g (x : Fin (u i)) : Σ i, Fin (u i) := ⟨i,x⟩
  have hg : Function.Injective g := sigma_mk_injective (β := fun j => Fin (u j)) (i := i)
  rw [← Nat.card_fin (u i), ← Set.ncard_range_of_injective hg]
  refine (Set.ncard_le_ncard ?_).trans h
  rintro _ ⟨x,rfl⟩
  let t := Function.update (fun j => (⟨0,hu j⟩ : Fin (u j))) i x
  exact ⟨⟨_,transversal_mem t,(mem_transversal t i x).mpr (Function.update_self _ _ _)⟩,rfl⟩

end Thresholds.Partite
end
