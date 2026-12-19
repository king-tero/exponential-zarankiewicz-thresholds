import Thresholds.PartDefs

/-! Pulling a cone in a transversal host back to a single missing part. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Partite

variable {d k n S t J : ℕ} {X : Type*}

private theorem row_entry {e : Fin d × Fin k ↪ Fin n} {D : Fin n → Fin d × Fin k}
    (hD : Function.LeftInverse D e) {z : Fin n} {w : Fin d → Fin k} (hz : z ∈ row e w) :
    w (D z).1 = (D z).2 ∧ e ((D z).1, w (D z).1) = z := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  rw [hD]
  exact ⟨rfl, rfl⟩

/-- In a transversal row, removing one vertex removes exactly its part. -/
private theorem row_parts {e : Fin d × Fin k ↪ Fin n} {D : Fin n → Fin d × Fin k}
    (hD : Function.LeftInverse D e) {a : X ↪ Fin n} {b : Fin n} (hab : ∀ x, a x ≠ b)
    {u : Finset X} {w : Fin d → Fin k} (hw : row e w = insert b (u.map a)) (r : Fin d) :
    r ≠ (D b).1 ↔ ∃ x ∈ u, (D (a x)).1 = r := by
  constructor
  · intro hr
    have hrow : e (r, w r) ∈ row e w := Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
    rw [hw] at hrow
    have hne : e (r, w r) ≠ b := by
      intro he
      exact hr (by rw [← he, hD])
    obtain ⟨x, hx, he⟩ := Finset.mem_map.mp (Finset.mem_of_mem_insert_of_ne hrow hne)
    exact ⟨x, hx, by rw [he, hD]⟩
  · rintro ⟨x, hx, rfl⟩ he
    have ha : a x ∈ row e w := by
      rw [hw]
      exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem a hx)
    have hb : b ∈ row e w := by rw [hw]; exact Finset.mem_insert_self _ _
    have h := (row_entry hD ha).2
    rw [he, (row_entry hD hb).2] at h
    exact hab x h.symm

theorem excludes (e : Fin d × Fin k ↪ Fin n) {R : (Fin d → Fin k) → Prop}
    (hR : avoids R S J t) (hd : 2 ≤ d) (hk : 0 < k) (ht : 0 < t) (hS : 2 ≤ S)
    (F : Finset (Finset X)) (hc : F.card = S) (hu : ∀ f ∈ F, f.card = d-1)
    (hb : bounded F d J) : ¬ App.containsCone (imageHost e R) F t := by
  classical
  rintro ⟨f, hf⟩
  let a : X ↪ Fin n := Function.Embedding.inl.trans f
  let b : Fin t ↪ Fin n := Function.Embedding.inr.trans f
  have hab (j : Fin t) (x : X) : a x ≠ b j := fun he => Sum.inl_ne_inr (f.injective he)
  let g := (Finset.equivFinOfCardEq hc).symm
  have hrows (i : Fin S) (j : Fin t) :
      ∃ w, R w ∧ row e w = insert (b j) ((g i).val.map a) := hf _ (g i).property j
  choose w hw hrow using hrows
  let _ : Nonempty (Fin d × Fin k) := ⟨⟨0, by omega⟩, ⟨0, hk⟩⟩
  let D := Function.invFun e
  have hD : Function.LeftInverse D e := Function.leftInverse_invFun e.injective
  let α : X → Fin d := fun x => (D (a x)).1
  let label : X → Fin k := fun x => (D (a x)).2
  let j₀ : Fin t := ⟨0, ht⟩
  let i₀ : Fin S := ⟨0, by omega⟩
  let p := (D (b j₀)).1
  let E := fun i => w i j₀
  have hparts (i : Fin S) (r : Fin d) : r ≠ p ↔ ∃ x ∈ (g i).val, α x = r :=
    row_parts hD (hab j₀) (hrow i j₀) r
  have hcommon (j : Fin t) : (D (b j)).1 = p := by
    by_contra hne
    exact (row_parts hD (hab j) (hrow i₀ j) _).mpr ((hparts i₀ _).mp hne) rfl
  have hbase (i : Fin S) (j : Fin t) (x : X) (hx : x ∈ (g i).val) :
      w i j (α x) = label x ∧ e (α x, w i j (α x)) = a x := by
    apply row_entry hD
    rw [hrow]
    exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem a hx)
  have hdif : distinct p E := by
    intro i j hij
    apply g.injective
    apply Subtype.ext
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hu _ (g j).property, hu _ (g i).property])
    intro x hx
    have hxp := (hparts i (α x)).mpr ⟨x, hx, rfl⟩
    have hxj : a x ∈ row e (E j) := by
      rw [← (hbase i j₀ x hx).2]
      exact Finset.mem_image.mpr ⟨α x, Finset.mem_univ _, by rw [← hij _ hxp]⟩
    change a x ∈ row e (w j j₀) at hxj
    rw [hrow] at hxj
    exact (Finset.mem_map' a).mp (Finset.mem_of_mem_insert_of_ne hxj (hab j₀ x))
  have hshort : short p E J := by
    have hcol (u : Finset X) (huF : u ∈ F) (r : Fin d) :
        r ≠ p ↔ ∃ x ∈ u, α x = r := by
      obtain ⟨i, hi⟩ := g.surjective ⟨u, huF⟩
      simpa only [hi] using hparts i r
    let _ : Finite X := Finite.of_injective a a.injective
    intro r hr
    refine (Set.ncard_le_ncard (t := label '' {x | (∃ u ∈ F, x ∈ u) ∧ α x = r}) ?_).trans
      ((Set.ncard_image_le (Set.toFinite _)).trans (hb p α hcol r hr))
    rintro _ ⟨i, rfl⟩
    obtain ⟨x, hx, hxr⟩ := (hparts i _).mp hr
    exact ⟨x, ⟨⟨_, (g i).property, hx⟩, hxr⟩, by rw [← hxr]; exact (hbase i j₀ x hx).1.symm⟩
  let c := fun j => (D (b j)).2
  have hapex (i : Fin S) (j : Fin t) : w i j p = c j ∧ e (p, w i j p) = b j := by
    have hmem : b j ∈ row e (w i j) := by rw [hrow]; exact Finset.mem_insert_self _ _
    simpa only [hcommon j] using row_entry hD hmem
  have hcj (j : Fin t) : e (p, c j) = b j := by
    rw [← (hapex i₀ j).1, (hapex i₀ j).2]
  have hinj : Function.Injective c := by
    intro j l he
    apply b.injective
    rw [← hcj j, ← hcj l, he]
  apply (hR p E hdif hshort).not_ge
  rw [← Nat.card_fin t, ← Set.ncard_range_of_injective hinj]
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨j, rfl⟩ i
  suffices Function.update (E i) p (c j) = w i j by rw [this]; exact hw i j
  funext r
  by_cases hr : r = p
  · rw [hr, Function.update_self, (hapex i j).1]
  · obtain ⟨x, hx, hxr⟩ := (hparts i r).mp hr
    rw [Function.update_of_ne hr, ← hxr]
    exact (hbase i j₀ x hx).1.trans (hbase i j x hx).1.symm

end Thresholds.Partite
