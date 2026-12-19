import Thresholds.WindowDefs

/-! Double counting labelled bicliques by fixing either ordered tuple. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window

variable {X Y : Type*} [Fintype X] [Fintype Y] {A : X → Y → Prop} {s t : ℕ}

theorem count_columns (A : X → Y → Prop) (b a : ℕ) :
    count A b a = ∑ g : Fin a ↪ Y, (common A g).ncard.descFactorial b := by
  classical
  rw [count, ← Nat.card_coe_set_eq]
  let P (g : Fin a ↪ Y) (f : Fin b ↪ X) := biclique A f g
  refine (Nat.card_congr (((Equiv.prodComm _ _).subtypeEquiv fun _ => Iff.rfl).trans
    (Equiv.subtypeProdEquivSigmaSubtype P))).trans ?_
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun g _ => ?_
  refine (Nat.card_congr (Equiv.codRestrict (Fin b) (common A g))).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

theorem count_rows (A : X → Y → Prop) (b a : ℕ) :
    count A b a = ∑ f : Fin b ↪ X, {y | ∀ i, A (f i) y}.ncard.descFactorial a := by
  have h : count A b a = count (flip A) a b := by
    unfold count
    exact Set.ncard_congr' ((Equiv.prodComm _ _).subtypeEquiv fun _ => forall_comm)
  exact h.trans (count_columns (flip A) a b)

theorem count_sparse (h : sparse A s t) (a : ℕ) :
    count A s a ≤ (Fintype.card X)^s * t^a := by
  rw [count_rows]
  calc
    _ ≤ ∑ _ : Fin s ↪ X, t^a := Finset.sum_le_sum fun f _ =>
      (Nat.descFactorial_le a (h f)).trans (Nat.descFactorial_le_pow t a)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
        Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _)

end Thresholds.Window
