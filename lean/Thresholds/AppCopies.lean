import Thresholds.Applications

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.App

variable {n v : ℕ}

/-- Keep the vertices separately, since the edge family need not cover them. -/
def copyImage (J : Finset (Finset (Fin v))) (f : Fin v ↪ Fin n) :
    Finset (Fin n) × Finset (Finset (Fin n)) :=
  (Finset.univ.map f, J.map (Finset.mapEmbedding f).toEmbedding)

def copyImages (J : Finset (Finset (Fin v))) (H : Host n) :
    Set (Finset (Fin n) × Finset (Finset (Fin n))) :=
  copyImage J '' {f : Fin v ↪ Fin n | ∀ e ∈ J, H (e.map f)}

theorem automorphisms_pos (J : Finset (Finset (Fin v))) : 0 < automorphisms J := by
  apply (Set.ncard_pos (Set.toFinite _)).mpr
  refine ⟨Equiv.refl _, fun e he => ?_⟩
  rwa [Equiv.refl_toEmbedding, Finset.map_refl]

private theorem image_of_perm {J : Finset (Finset (Fin v))} (f : Fin v ↪ Fin n)
    (π : Equiv.Perm (Fin v)) (hπ : ∀ e ∈ J, e.map π.toEmbedding ∈ J) :
    copyImage J (π.toEmbedding.trans f) = copyImage J f := by
  apply Prod.ext
  · exact (Finset.map_map π.toEmbedding f Finset.univ).symm.trans
      (congrArg (Finset.map f) (Finset.map_univ_equiv π))
  · unfold copyImage
    dsimp only
    apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_map, Finset.card_map])
    intro t ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp ht
    change e.map (π.toEmbedding.trans f) ∈ _
    rw [← Finset.map_map]
    exact Finset.mem_map_of_mem (Finset.mapEmbedding f).toEmbedding (hπ e he)

private theorem perm_of_image {J : Finset (Finset (Fin v))} {f g : Fin v ↪ Fin n}
    (h : copyImage J g = copyImage J f) :
    ∃ π : Equiv.Perm (Fin v), (∀ e ∈ J, e.map π.toEmbedding ∈ J) ∧
      π.toEmbedding.trans f = g := by
  have hv : Finset.univ.map g = Finset.univ.map f := congrArg Prod.fst h
  have he : J.map (Finset.mapEmbedding g).toEmbedding =
      J.map (Finset.mapEmbedding f).toEmbedding := congrArg Prod.snd h
  have hex (i : Fin v) : ∃ j, f j = g i := by
    have hm := Finset.mem_map_of_mem g (Finset.mem_univ i)
    rw [hv] at hm
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hm
    exact ⟨j, hj⟩
  choose a ha using hex
  have hinj : Function.Injective a := fun i j hij =>
    g.injective ((ha i).symm.trans ((congrArg f hij).trans (ha j)))
  let π := Equiv.ofBijective a (Finite.injective_iff_bijective.mp hinj)
  have hπ : π.toEmbedding.trans f = g := Function.Embedding.ext ha
  refine ⟨π, ?_, hπ⟩
  intro e hm
  have hmem := Finset.mem_map_of_mem (Finset.mapEmbedding g).toEmbedding hm
  rw [he] at hmem
  change e.map g ∈ J.map (Finset.mapEmbedding f).toEmbedding at hmem
  rw [← hπ, ← Finset.map_map] at hmem
  exact (Finset.mem_map' (Finset.mapEmbedding f).toEmbedding).mp hmem


/-- Choose a labelling of each image. Composing this labelling with the automorphisms
of J parametrizes its fibre, including every choice of labels on the isolated vertices. -/
theorem copies_equiv (J : Finset (Finset (Fin v))) (H : Host n) :
    ∃ φ : (↥(copyImages J H) × {π : Equiv.Perm (Fin v) // ∀ e ∈ J, e.map π.toEmbedding ∈ J}) ≃
      {f : Fin v ↪ Fin n // ∀ e ∈ J, H (e.map f)},
      ∀ z, copyImage J (φ z).val = z.1.val := by
  let Aut := {π : Equiv.Perm (Fin v) // ∀ e ∈ J, e.map π.toEmbedding ∈ J}
  let Inj := {f : Fin v ↪ Fin n // ∀ e ∈ J, H (e.map f)}
  have hex (y : copyImages J H) : ∃ f : Inj, copyImage J f.val = y.val := by
    obtain ⟨f, hf, he⟩ := y.property
    exact ⟨⟨f, hf⟩, he⟩
  choose rep hrep using hex
  let label (z : ↥(copyImages J H) × Aut) : Inj :=
    ⟨z.2.val.toEmbedding.trans (rep z.1).val, fun e he => by
      rw [← Finset.map_map]
      exact (rep z.1).property _ (z.2.property e he)⟩
  have him (z) : copyImage J (label z).val = z.1.val :=
    (image_of_perm _ _ z.2.property).trans (hrep z.1)
  have hi : Function.Injective label := by
    rintro ⟨y, a⟩ ⟨z, b⟩ h
    have hy : y = z := by
      apply Subtype.ext
      exact (him (y, a)).symm.trans ((congrArg (fun f : Inj => copyImage J f.val) h).trans
        (him (z, b)))
    subst z
    refine Prod.ext rfl (Subtype.ext (Equiv.ext ?_))
    intro i
    exact (rep y).val.injective (congrArg (fun f : Inj => f.val i) h)
  have hs : Function.Surjective label := by
    intro f
    let y : copyImages J H := ⟨copyImage J f.val, f.val, f.property, rfl⟩
    obtain ⟨π, hπ, he⟩ := perm_of_image (f := (rep y).val) (g := f.val) (hrep y).symm
    exact ⟨(y, ⟨π, hπ⟩), Subtype.ext he⟩
  exact ⟨Equiv.ofBijective label ⟨hi, hs⟩, him⟩

theorem images_mul (J : Finset (Finset (Fin v))) (H : Host n) :
    (copyImages J H).ncard * automorphisms J = injections J H := by
  obtain ⟨e, _⟩ := copies_equiv J H
  rw [automorphisms, injections, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_congr e

theorem copies_eq_ncard_images (J : Finset (Finset (Fin v))) (H : Host n) :
    copies J H = (copyImages J H).ncard := by
  rw [copies, ← images_mul J H, Nat.mul_div_cancel _ (automorphisms_pos J)]

theorem copies_mul (J : Finset (Finset (Fin v))) (H : Host n) :
    copies J H * automorphisms J = injections J H := by
  rw [copies_eq_ncard_images, images_mul]

end Thresholds.App
end
