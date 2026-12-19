import Thresholds.WindowDefs
import Mathlib.Data.Fin.Tuple.Embedding

/-! Splitting a labelled biclique at its first row. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window

variable {X Y : Type*} {s t : ℕ} {A : X → Y → Prop}

private def prepend (x : X) (f : Fin s ↪ {r : X // r ≠ x}) : Fin (s+1) ↪ X :=
  Fin.Embedding.cons (f.trans (Function.Embedding.subtype _)) (a := x) (by
    rintro ⟨i, hi⟩
    exact (f i).property hi)

private abbrev Config (A : X → Y → Prop) (b a : ℕ) :=
  ↥{p : (Fin b ↪ X) × (Fin a ↪ Y) | biclique A p.1 p.2}

private def stepEquiv (A : X → Y → Prop) (b a : ℕ) :
    Config A (b+1) a ≃ Σ x, Config (step A x) b a where
  toFun p := ⟨p.val.1 0, ⟨(Fin.Embedding.tail p.val.1).codRestrict _
    (fun i => p.val.1.injective.ne (Fin.succ_ne_zero i)),
    p.val.2.codRestrict _ (p.property 0)⟩, fun i j => p.property i.succ j⟩
  invFun p := ⟨⟨prepend p.1 p.2.val.1, p.2.val.2.trans (Function.Embedding.subtype _)⟩, by
    intro i j
    cases i using Fin.cases with
    | zero => exact (p.2.val.2 j).property
    | succ i => exact p.2.property i j⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext (Function.Embedding.ext ?_) rfl)
    intro i
    cases i using Fin.cases <;> rfl
  right_inv _ := rfl

theorem count_step [Fintype X] [Fintype Y] (A : X → Y → Prop) (b a : ℕ) :
    count A (b+1) a = ∑ x, count (step A x) b a := by
  rw [count, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr (stepEquiv A b a)).trans ?_
  rw [Nat.card_sigma]
  exact Finset.sum_congr rfl fun _ _ => Nat.card_coe_set_eq _

theorem count_zero [Fintype X] [Fintype Y] (A : X → Y → Prop) (a : ℕ) :
    count A 0 a = (Fintype.card Y).descFactorial a := by
  simp [count, biclique, Set.ncard_univ, Nat.card_eq_fintype_card]

theorem step_sparse [Finite Y] (h : sparse A (s+1) t) (x : X) : sparse (step A x) s t := by
  intro f
  refine (Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans
    (h (prepend x f))
  intro y hy i
  cases i using Fin.cases with
  | zero => exact y.property
  | succ i => exact hy i

end Thresholds.Window
