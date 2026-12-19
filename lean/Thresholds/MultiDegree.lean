import Thresholds.MultiDefs

/-! The labelled extension count as a sum of falling factorials of common degrees. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Multi

open Classical

variable {X : Type*} {n b : ℕ}

private def common (F : Finset (Finset X)) (H : App.Host n) (f : X ↪ Fin n) : Set (Fin n) :=
  {x | x ∉ Set.range f ∧ ∀ e ∈ F, H (insert x (e.map f))}

private def join {F : Finset (Finset X)} {H : App.Host n} (f : X ↪ Fin n)
    (g : Fin b ↪ common F H f) : (X ⊕ Fin b) ↪ Fin n where
  toFun := Sum.elim f (fun j => (g j).val)
  inj' := by
    rintro (x | i) (y | j) h
    · exact congrArg Sum.inl (f.injective h)
    · exact ((g j).property.1 ⟨x, h⟩).elim
    · exact ((g i).property.1 ⟨y, h.symm⟩).elim
    · exact congrArg Sum.inr (g.injective (Subtype.ext h))

private def splitExtension (F : Finset (Finset X)) (b : ℕ) (H : App.Host n) :
    {r : (X ⊕ Fin b) ↪ Fin n // hit (extend F b) H r} ≃
      Σ f : X ↪ Fin n, Fin b ↪ common F H f where
  toFun r := ⟨Function.Embedding.inl.trans r.val,
    (Function.Embedding.inr.trans r.val).codRestrict _ (by
      intro j
      constructor
      · rintro ⟨x, hx⟩
        exact Sum.inl_ne_inr (r.val.injective hx)
      · intro e he
        have h := r.property _ (mem_extend.mpr ⟨e, he, j, rfl⟩)
        rw [Finset.map_insert, Finset.map_map] at h
        exact h)⟩
  invFun p := ⟨join p.1 p.2, by
    intro D hD
    obtain ⟨e, he, j, rfl⟩ := mem_extend.mp hD
    rw [Finset.map_insert, Finset.map_map]
    exact (p.2 j).property.2 e he⟩
  left_inv r := by
    refine Subtype.ext (Function.Embedding.ext ?_)
    rintro (x | j) <;> rfl
  right_inv _ := rfl

theorem degree_count [Fintype X] (F : Finset (Finset X)) (b : ℕ) (H : App.Host n) :
    count (extend F b) H = ∑ f : X ↪ Fin n, (degree F H f).descFactorial b := by
  rw [count, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr (splitExtension F b H)).trans ?_
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rfl

end Thresholds.Multi
