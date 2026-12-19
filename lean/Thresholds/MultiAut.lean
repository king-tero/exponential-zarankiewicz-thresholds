import Thresholds.MultiAsymptotic

/-! Permuting vertices within each part of a complete multipartite box. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi

open Thresholds.Partite

variable {r a : ℕ} {u : Fin r → ℕ}

private def preserving {X : Type*} (F : Finset (Finset X)) : Set (Equiv.Perm X) :=
  {π | ∀ e ∈ F, e.map π.toEmbedding ∈ F}

private theorem aut_unlabelled (u : Fin r → ℕ) (a : ℕ) :
    aut u a = ((preserving (box u a)).ncard : ℝ) := by
  unfold aut App.automorphisms
  apply congrArg Nat.cast
  symm
  let e := Finite.equivFin (V u a)
  refine Set.ncard_congr' (e.permCongr.subtypeEquiv fun π => ?_)
  change (∀ D ∈ box u a, D.map π.toEmbedding ∈ box u a) ↔
    ∀ D ∈ labelled (box u a), D.map (e.permCongr π).toEmbedding ∈ labelled (box u a)
  rw [labelled, Finset.forall_mem_map]
  refine forall_congr' fun D => forall_congr' fun _ => ?_
  change _ ↔ (D.map e.toEmbedding).map (e.permCongr π).toEmbedding ∈
    (box u a).map (Finset.mapEmbedding e.toEmbedding).toEmbedding
  have hc : e.toEmbedding.trans (e.permCongr π).toEmbedding =
      π.toEmbedding.trans e.toEmbedding := by
    ext x
    simp [Equiv.permCongr_apply]
  rw [Finset.map_map, hc, ← Finset.map_map]
  exact (Finset.mem_map' (Finset.mapEmbedding e.toEmbedding).toEmbedding).symm

private abbrev PartPerms (u : Fin r → ℕ) (a : ℕ) :=
  (∀ i, Equiv.Perm (Fin (u i))) × Equiv.Perm (Fin a)

private def within (p : PartPerms u a) : Equiv.Perm (V u a) :=
  Equiv.sumCongr (Equiv.sigmaCongrRight p.1) p.2

private theorem within_injective : Function.Injective (within (u := u) (a := a)) := by
  intro p q h
  apply Prod.ext
  · funext i
    apply Equiv.ext
    intro x
    have he := DFunLike.congr_fun h (Sum.inl ⟨i, x⟩)
    exact sigma_mk_injective (β := fun i => Fin (u i)) (i := i) (Sum.inl.inj he)
  · exact Equiv.ext fun x => Sum.inr.inj (DFunLike.congr_fun h (Sum.inr x))

private theorem within_preserves (p : PartPerms u a) : within p ∈ preserving (box u a) := by
  classical
  intro D hD
  obtain ⟨e, he, j, rfl⟩ := mem_extend.mp hD
  let _ : DecidableEq (Fin r) := Classical.typeDecidableEq _
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
  let _ : DecidableEq (Σ i, Fin (u i)) := Classical.typeDecidableEq _
  rw [Finset.map_insert, Finset.map_map]
  apply mem_extend.mpr
  refine ⟨_, transversal_mem (fun i => p.1 i (t i)), p.2 j, ?_⟩
  unfold transversal
  rw [Finset.map_map, Finset.map_map]
  rfl

private theorem within_card (u : Fin r → ℕ) (a : ℕ) :
    (Set.range (within (u := u) (a := a))).ncard = (∏ i, (u i).factorial) * a.factorial := by
  rw [Set.ncard_range_of_injective within_injective]
  simp only [PartPerms, Nat.card_prod, Nat.card_pi, Nat.card_perm, Nat.card_fin]

theorem aut_lower (u : Fin r → ℕ) (a : ℕ) :
    (((∏ i, (u i).factorial) * a.factorial : ℕ) : ℝ) ≤ aut u a := by
  rw [aut_unlabelled, ← within_card, Nat.cast_le]
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨p, rfl⟩
  exact within_preserves p

/-- A vertex and all vertices that never occur in an edge with it. -/
private def peers {X : Type*} (F : Finset (Finset X)) (x : X) : Set X :=
  {y | ∀ D ∈ F, x ∈ D → y ∈ D → x = y}

private theorem peers_card {X : Type*} [Fintype X] {F : Finset (Finset X)}
    {π : Equiv.Perm X} (hπ : π ∈ preserving F) (x : X) :
    (peers F (π x)).ncard = (peers F x).ncard := by
  have hle (z : X) : (peers F (π z)).ncard ≤ (peers F z).ncard := by
    refine Set.ncard_le_ncard_of_injOn π.symm ?_ π.symm.injective.injOn
    intro y hy D hD hz hyD
    apply π.injective
    rw [π.apply_symm_apply]
    refine hy _ (hπ D hD) (Finset.mem_map_of_mem _ hz) ?_
    exact Finset.mem_map.mpr ⟨_, hyD, π.apply_symm_apply y⟩
  exact (Finset.sum_eq_sum_iff_of_le (fun z _ => hle z)).mp
    (Equiv.sum_comp π (fun z => (peers F z).ncard)) x (Finset.mem_univ _)

private def partSize (x : V u a) : ℕ := Sum.elim (fun y => u y.1) (fun _ => a) x

private theorem peers_size (hu : ∀ i, 0 < u i) (ha : 0 < a) (x : V u a) :
    (peers (box u a) x).ncard = partSize x := by
  classical
  let _ : DecidableEq (Σ i, Fin (u i)) := Classical.typeDecidableEq _
  let t : ∀ i, Fin (u i) := fun i => ⟨0, hu i⟩
  let D (f : ∀ i, Fin (u i)) (j : Fin a) : Finset (V u a) :=
    insert (Sum.inr j) ((transversal f).map Function.Embedding.inl)
  have hm (f j) : D f j ∈ box u a := mem_extend.mpr ⟨_, transversal_mem f, j, rfl⟩
  have hl (f j i y) : Sum.inl ⟨i, y⟩ ∈ D f j ↔ f i = y := by
    simp [D, Finset.mem_map, mem_transversal]
  have hr (f j y) : Sum.inr y ∈ D f j ↔ y = j := by simp [D, Finset.mem_map]
  have hrep (A) (hA : A ∈ box u a) : ∃ f j, D f j = A := by
    obtain ⟨e, he, j, rfl⟩ := mem_extend.mp hA
    simp only [complete, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨f, rfl⟩ := he
    exact ⟨f, j, rfl⟩
  rcases x with ⟨i, x⟩ | x
  · let b (y : Fin (u i)) : V u a := Sum.inl ⟨i, y⟩
    have hbi : Function.Injective b :=
      Sum.inl_injective.comp (sigma_mk_injective (β := fun j => Fin (u j)) (i := i))
    have he : peers (box u a) (b x) = Set.range b := by
      ext y
      constructor
      · intro hy
        rcases y with ⟨k, y⟩ | y
        · by_cases hik : i = k
          · subst k
            exact ⟨y, rfl⟩
          let f := Function.update (Function.update t i x) k y
          have heq := hy _ (hm f ⟨0, ha⟩) ((hl _ _ _ _).mpr (by simp [f, hik]))
            ((hl _ _ _ _).mpr (by simp [f]))
          exact (hik (congrArg Sigma.fst (Sum.inl.inj heq))).elim
        · exact (Sum.inl_ne_inr (hy _ (hm (Function.update t i x) y)
            ((hl _ _ _ _).mpr (by simp)) ((hr _ _ _).mpr rfl))).elim
      · rintro ⟨y, rfl⟩ A hA hx hy
        obtain ⟨f, j, rfl⟩ := hrep A hA
        exact congrArg b (((hl f j i x).mp hx).symm.trans ((hl f j i y).mp hy))
    exact congrArg Set.ncard he |>.trans
      ((Set.ncard_range_of_injective hbi).trans (Nat.card_fin _))
  · have he : peers (box u a) (Sum.inr x) = Set.range Sum.inr := by
      ext y
      constructor
      · intro hy
        rcases y with ⟨k, y⟩ | y
        · exact (Sum.inr_ne_inl (hy _ (hm (Function.update t k y) x)
            ((hr _ _ _).mpr rfl) ((hl _ _ _ _).mpr (by simp)))).elim
        · exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩ A hA hx hy
        obtain ⟨f, j, rfl⟩ := hrep A hA
        exact congrArg Sum.inr (((hr f j x).mp hx).trans ((hr f j y).mp hy).symm)
    rw [he, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
    rfl

private theorem restrict_perm {X Y : Type*} [Finite Y] (b : Y ↪ X) (π : Equiv.Perm X)
    (hb : ∀ x, π (b x) ∈ Set.range b) : ∃ p : Equiv.Perm Y, ∀ x, b (p x) = π (b x) := by
  choose f hf using hb
  have hi : Function.Injective f := by
    intro x y hxy
    exact b.injective (π.injective ((hf x).symm.trans ((congrArg b hxy).trans (hf y))))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), hf⟩

/-- Distinct positive part sizes rule out automorphisms interchanging parts. -/
theorem aut_eq (hu : ∀ i, 0 < u i) (ha : 0 < a) (hi : Function.Injective u)
    (hne : ∀ i, u i ≠ a) :
    aut u a = (((∏ i, (u i).factorial) * a.factorial : ℕ) : ℝ) := by
  apply le_antisymm _ (aut_lower u a)
  rw [aut_unlabelled, ← within_card, Nat.cast_le]
  refine Set.ncard_le_ncard ?_
  intro π hπ
  have hp (x) : partSize (π x) = partSize x := by
    rw [← peers_size hu ha, ← peers_size hu ha, peers_card hπ]
  let b (i : Fin r) : Fin (u i) ↪ V u a :=
    ⟨fun x => Sum.inl ⟨i, x⟩, Sum.inl_injective.comp
      (sigma_mk_injective (β := fun j => Fin (u j)) (i := i))⟩
  have hb (i) (x) : π (b i x) ∈ Set.range (b i) := by
    have h := hp (b i x)
    generalize π (b i x) = y at h ⊢
    rcases y with ⟨k, y⟩ | y
    · have hk : k = i := hi h
      subst k
      exact ⟨y, rfl⟩
    · exact (hne i h.symm).elim
  have hr (x : Fin a) : π (Sum.inr x) ∈ Set.range Sum.inr := by
    have h := hp (Sum.inr x)
    generalize π (Sum.inr x) = y at h ⊢
    rcases y with ⟨k, y⟩ | y
    · exact (hne k h).elim
    · exact ⟨y, rfl⟩
  choose p hp' using fun i => restrict_perm (b i) π (hb i)
  obtain ⟨q, hq⟩ := restrict_perm Function.Embedding.inr π hr
  refine ⟨(p, q), Equiv.ext ?_⟩
  rintro (⟨i, x⟩ | x)
  · exact hp' i x
  · exact hq x

end Thresholds.Multi
