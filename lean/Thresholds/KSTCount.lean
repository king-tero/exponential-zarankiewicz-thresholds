import Thresholds.SidedDefs
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Embedding

/-! Double counting incidences between columns and ordered tuples of rows. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Sided

variable {m n s t : ℕ}

def colDegree (A : Fin m → Fin n → Prop) (j : Fin n) : ℕ :=
  {i | A i j}.ncard

private theorem count_as_sum {Z : Type*} [Fintype Z] (p : Z → Prop) [DecidablePred p] :
    {z | p z}.ncard = ∑ z, if p z then 1 else 0 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Finset.sum_boole, Nat.cast_id]
  exact Fintype.card_subtype p

private theorem swap_count {X Y : Type*} [Fintype X] [Fintype Y] (P : X → Y → Prop) :
    ∑ y, {x | P x y}.ncard = ∑ x, {y | P x y}.ncard := by
  classical
  simp only [count_as_sum]
  exact Finset.sum_comm

theorem sum_colDegree (A : Fin m → Fin n → Prop) :
    ∑ j, colDegree A j = ones A :=
  swap_count A

private theorem ordered_rows (A : Fin m → Fin n → Prop) (j : Fin n) (s : ℕ) :
    (colDegree A j).descFactorial s = {r : Fin s ↪ Fin m | ∀ i, A (r i) j}.ncard := by
  classical
  let X := {i | A i j}
  change X.ncard.descFactorial s = {r : Fin s ↪ Fin m | ∀ i, r i ∈ X}.ncard
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Eq.trans ?_ (Nat.card_congr (Equiv.codRestrict (Fin s) X)).symm
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin]

theorem kst_count_descFactorial {A : Fin m → Fin n → Prop} (h : avoids A s t) :
    ∑ j, (colDegree A j).descFactorial s ≤ (t-1) * m.descFactorial s := by
  classical
  simp_rw [ordered_rows]
  rw [swap_count (fun (r : Fin s ↪ Fin m) (j : Fin n) => ∀ i, A (r i) j)]
  calc
    _ ≤ ∑ _ : Fin s ↪ Fin m, (t-1) := by
      refine Finset.sum_le_sum fun r _ => ?_
      let Y := {j | ∀ i, A (r i) j}
      change Y.ncard ≤ t-1
      by_contra! ht
      have hc : Fintype.card (Fin t) ≤ Fintype.card Y := by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        omega
      obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le hc
      exact h r (c.trans (Function.Embedding.subtype (· ∈ Y))) fun i j => (c j).property i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
        Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_comm]

theorem kst_count {A : Fin m → Fin n → Prop} (h : avoids A s t) :
    ∑ j, (colDegree A j).descFactorial s ≤ (t-1) * m^s :=
  (kst_count_descFactorial h).trans (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))

end Thresholds.Sided
end
