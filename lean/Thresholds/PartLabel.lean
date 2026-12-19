import Thresholds.PartPattern

/-! Labelling a partite pattern in a host of transversal edges. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Partite

theorem occurrence_le {X : Type*} {d n k : ℕ} {F : Finset (Finset X)}
    {π : X → Fin d} {w : F → Fin d → X} (h : presents F π w)
    (e : Fin d × Fin k ↪ Fin n) (R : (Fin d → Fin k) → Prop) :
    occurrences w R ≤ Multi.count F (imageHost e R) := by
  let lift (f : X ↪ Fin k) : X ↪ Fin n :=
    ⟨fun x => e (π x, f x), fun _ _ hxy => f.injective (Prod.mk.inj (e.injective hxy)).2⟩
  refine Set.ncard_le_ncard_of_injOn lift ?_ ?_
  · intro f hf E hE
    let D : F := ⟨E,hE⟩
    refine ⟨f ∘ w D, hf D, ?_⟩
    apply Finset.coe_injective
    have hD : Set.range (w D) = (E : Set X) := h.2 D
    rw [row, Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.coe_map,
      ← hD, ← Set.range_comp]
    apply congrArg Set.range
    funext i
    change e (i, f (w D i)) = e (π (w D i), f (w D i))
    rw [h.1 D i]
  · intro f _ g _ hfg
    exact Function.Embedding.ext fun x =>
      (Prod.mk.inj (e.injective (congrArg (fun z : X ↪ Fin n => z x) hfg))).2

theorem box_partite {r : ℕ} (u : Fin r → ℕ) (a : ℕ) :
    partite (Multi.box u a) (r+1) := by
  let π : Multi.V u a → Fin (r+1) := Sum.elim (fun x => x.1.succ) (fun _ => 0)
  have hw : ∀ D : Multi.box u a, ∃ b : Fin (r+1) → Multi.V u a,
      (∀ i, π (b i) = i) ∧ Set.range b = (D.val : Set _) := by
    intro D
    obtain ⟨E,hE,j,hj⟩ := Multi.mem_extend.mp D.property
    simp only [complete, Finset.mem_image, Finset.mem_univ, true_and] at hE
    obtain ⟨t,rfl⟩ := hE
    refine ⟨Fin.cons (Sum.inr j) (fun i => Sum.inl ⟨i,t i⟩), ?_, ?_⟩
    · intro i
      cases i using Fin.cases <;> rfl
    · rw [← hj, Fin.range_cons]
      simp only [Finset.coe_insert, Finset.coe_map, transversal,
        Finset.coe_univ, Set.image_univ, ← Set.range_comp]
      rfl
  choose w hwπ hwr using hw
  exact ⟨π, w, hwπ, hwr⟩

end Thresholds.Partite
