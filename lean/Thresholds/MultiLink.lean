import Thresholds.MultiDefs

/-! Counting labelled extensions by fixing the images of the new vertices. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi

variable {X : Type*} {n b : ℕ} {F : Finset (Finset X)} {H : App.Host n}

private def splitHit (f : ↥{f : X ⊕ Fin b ↪ Fin n | hit (extend F b) H f}) :
    Σ g : Fin b ↪ Fin n, ↥{a : X ↪ Fin n | hit F (link H g) a} := by
  classical
  refine ⟨Function.Embedding.inr.trans f.val, Function.Embedding.inl.trans f.val, ?_⟩
  intro e he j
  constructor
  · intro hj
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hj
    exact Sum.inl_ne_inr (f.val.injective hx)
  · have h := f.property _ (mem_extend.mpr ⟨e, he, j, rfl⟩)
    rw [Finset.map_insert, Finset.map_map] at h
    exact h

private theorem splitHit_injective :
    Function.Injective (splitHit (b := b) (F := F) (H := H)) := by
  intro f g h
  apply Subtype.ext
  apply Function.Embedding.ext
  rintro (x | j)
  · exact congrArg (fun z => z.2.val x) h
  · exact congrArg (fun z => z.1 j) h

theorem link_count {X : Type*} [Finite X] {n : ℕ}
    (F : Finset (Finset X)) (b : ℕ) (H : App.Host n) :
    count (extend F b) H ≤ ∑ g : Fin b ↪ Fin n, count F (link H g) := by
  have h := Nat.card_le_card_of_injective _ (splitHit_injective (b := b) (F := F) (H := H))
  rw [Nat.card_sigma] at h
  simpa only [Nat.card_coe_set_eq, count] using h

/-- Covering all original vertices forces every hit of the link to have
image disjoint from the chosen new vertices. -/
theorem link_count_eq {X : Type*} [Finite X] {n b : ℕ} {F : Finset (Finset X)}
    {H : App.Host n} (hf : covers F) :
    count (extend F b) H = ∑ g : Fin b ↪ Fin n, count F (link H g) := by
  classical
  have hsurj : Function.Surjective (splitHit (b := b) (F := F) (H := H)) := by
    rintro ⟨g, f, h⟩
    have hdis (x : X) (j : Fin b) : f x ≠ g j := by
      obtain ⟨e, he, hx⟩ := hf x
      intro hxy
      exact (h e he j).1 (Finset.mem_map.mpr ⟨x, hx, hxy⟩)
    let a : X ⊕ Fin b ↪ Fin n := ⟨Sum.elim f g, f.injective.sumElim g.injective hdis⟩
    have ha : hit (extend F b) H a := by
      intro D hD
      obtain ⟨e, he, j, rfl⟩ := mem_extend.mp hD
      rw [Finset.map_insert, Finset.map_map]
      exact (h e he j).2
    exact ⟨⟨a, ha⟩, rfl⟩
  have hc := Nat.card_congr (Equiv.ofBijective _ ⟨splitHit_injective, hsurj⟩)
  rw [Nat.card_sigma] at hc
  simpa only [Nat.card_coe_set_eq, count] using hc

theorem link_zero {X : Type*} [Finite X] {n b : ℕ} {F : Finset (Finset X)}
    {H : App.Host n} (hf : covers F) (hz : count (extend F b) H = 0)
    (g : Fin b ↪ Fin n) : count F (link H g) = 0 := by
  rw [link_count_eq hf] at hz
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz g
    (Finset.mem_univ _)

end Thresholds.Multi
