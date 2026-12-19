import Thresholds.WindowDefs

/-! Rectangular Kővári–Sós–Turán estimates after restricting and relabelling the rows. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window

variable {X Y : Type*} {A : X → Y → Prop} {s t : ℕ}

private theorem array_avoids [Finite Y] {m n : ℕ} (h : sparse A s t)
    (f : Fin m ↪ X) (g : Fin n ↪ Y) :
    Sided.avoids (fun i j => A (f i) (g j)) s (t+1) := by
  intro r c hc
  have hsub : Set.range (c.trans g) ⊆ {y | ∀ i, A ((r.trans f) i) y} := by
    rintro _ ⟨j, rfl⟩ i
    exact hc i j
  have hle := (Set.ncard_le_ncard hsub).trans (h (r.trans f))
  rw [Set.ncard_range_of_injective (c.trans g).injective, Nat.card_fin] at hle
  exact Nat.not_succ_le_self _ hle

private theorem reindex {Z : Type*} (e : Z ≃ X) (P : X → Prop) :
    {z | P (e z)}.ncard = {x | P x}.ncard :=
  Set.ncard_congr' (Equiv.subtypeEquiv e fun _ => Iff.rfl)


theorem factorial_bound {X Y : Type*} [Fintype X] [Fintype Y] {A : X → Y → Prop} {s t : ℕ}
    (_hs : 1 ≤ s) (h : sparse A s t) :
    ∑ y, (rows A y).descFactorial s ≤ t * (Fintype.card X)^s := by
  let f := (Fintype.equivFin X).symm
  let g := (Fintype.equivFin Y).symm
  have hkst := Sided.kst_count (array_avoids h f.toEmbedding g.toEmbedding)
  rw [Nat.add_sub_cancel] at hkst
  rw [← g.sum_comp (fun y => (rows A y).descFactorial s)]
  refine le_of_eq_of_le (Finset.sum_congr rfl ?_) hkst
  intro j _
  exact congrArg (fun a : ℕ => a.descFactorial s) (reindex f (fun x => A x (g j))).symm

theorem sum_bound {X Y : Type*} [Fintype X] [Fintype Y] {A : X → Y → Prop} {s t : ℕ}
    (hs : 1 ≤ s) (h : sparse A s t) (U : Finset X) :
    ∑ x ∈ U, (cols A x : ℝ) ≤
      (U.card : ℝ) * (t : ℝ)^(1/(s : ℝ)) * (Fintype.card Y : ℝ)^(1-1/(s : ℝ)) +
        (s : ℝ) * (Fintype.card Y : ℝ) := by
  let f := (Fintype.equivFin U).symm
  let g := (Fintype.equivFin Y).symm
  let a := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have he : Sided.ones (fun i j => A (a i) (g.toEmbedding j)) = ∑ x ∈ U, cols A x := by
    rw [Sided.ones, ← Finset.sum_coe_sort U (cols A), ← f.sum_comp (fun x => cols A x.val)]
    exact Finset.sum_congr rfl fun i _ => reindex g (A (a i))
  have hkst := Sided.kst hs (array_avoids h a g.toEmbedding)
  rw [he, Nat.cast_sum, Nat.add_sub_cancel, Fintype.card_coe, mul_comm (_ ^ _) (U.card : ℝ)] at hkst
  exact hkst.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le s 1)) (Nat.cast_nonneg _)))

end Thresholds.Window
