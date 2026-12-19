import Thresholds.WindowSwap

/-! Restricting the column set and counting ordered tuples supported there. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window
open scoped Classical

theorem part_sparse {X Y : Type*} [Fintype X] [Fintype Y] {A : X → Y → Prop} {s t : ℕ}
    (h : sparse A s t) (V : Set Y) : sparse (part A V) s t := by
  intro f
  refine le_trans ?_ (h f)
  exact Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hy => hy) Subtype.val_injective.injOn

variable {X Y : Type*}

theorem rows_part (A : X → Y → Prop) (V : Set Y) (y : V) :
    rows (part A V) y = rows A y.val := rfl

private theorem sum_inside [Fintype Y] (V : Set Y) (a : ℕ) (w : (Fin a ↪ Y) → ℕ) :
    (∑ g : Fin a ↪ Y, if ∀ i, g i ∈ V then w g else 0) =
      ∑ g : Fin a ↪ V, w (g.trans (Function.Embedding.subtype (· ∈ V))) := by
  rw [← Finset.sum_filter,
    Finset.sum_subtype _ (p := fun g : Fin a ↪ Y => ∀ i, g i ∈ V) (fun _ => by simp),
    ← (Equiv.codRestrict (Fin a) V).sum_comp]
  rfl

theorem count_part [Fintype X] [Fintype Y] (A : X → Y → Prop) (V : Set Y) (b a : ℕ) :
    count (part A V) b a = ∑ g : Fin a ↪ Y,
      if ∀ i, g i ∈ V then (common A g).ncard.descFactorial b else 0 := by
  rw [count_columns, sum_inside]
  rfl

theorem tuple_card [Fintype Y] (V : Set Y) (a : ℕ) :
    (∑ g : Fin a ↪ Y, if ∀ i, g i ∈ V then (1 : ℕ) else 0) = V.ncard.descFactorial a := by
  rw [sum_inside, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, Set.fintypeCard_eq_ncard, Nat.nsmul_eq_mul, mul_one]

end Thresholds.Window
