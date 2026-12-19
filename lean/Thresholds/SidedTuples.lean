import Thresholds.SidedDefs
import Mathlib.Data.Fintype.CardEmbedding

/-! Coordinatewise placements of a prescribed tuple pattern. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Sided

variable {I : Type} {u v : I → ℕ} {s m : ℕ}

abbrev Tuple (u : I → ℕ) := ∀ i, Fin (u i)

def tupleMap (f : ∀ i, Fin (u i) ↪ Fin (v i)) : Tuple u ↪ Tuple v where
  toFun x i := f i (x i)
  inj' := fun _ _ h => funext fun i => (f i).injective (congrFun h i)

def placements (F : Fin s ↪ Tuple u) (e : Tuple v ≃ Fin m) : Set (Fin s ↪ Fin m) :=
  Set.range fun f : ∀ i, Fin (u i) ↪ Fin (v i) => F.trans ((tupleMap f).trans e.toEmbedding)

theorem placement_mem (F : Fin s ↪ Tuple u) (e : Tuple v ≃ Fin m)
    (f : ∀ i, Fin (u i) ↪ Fin (v i)) :
    F.trans ((tupleMap f).trans e.toEmbedding) ∈ placements F e :=
  ⟨f, rfl⟩

variable [Fintype I]

theorem tuple_nat_card (u : I → ℕ) : Nat.card (Tuple u) = ∏ i, u i := by
  simp only [Tuple, Nat.card_pi, Nat.card_fin]

theorem tuple_card (u : I → ℕ) [Fintype (Tuple u)] :
    Fintype.card (Tuple u) = ∏ i, u i := by
  rw [← Nat.card_eq_fintype_card, tuple_nat_card]

theorem placements_card (F : Fin s ↪ Tuple u) (e : Tuple v ≃ Fin m) :
    (placements F e).ncard ≤ ∏ i, v i ^ u i := by
  rw [placements, ← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_pi]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  exact Nat.descFactorial_le_pow _ _

end Thresholds.Sided
