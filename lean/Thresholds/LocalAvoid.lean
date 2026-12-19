import Thresholds.LocalLemma
import Thresholds.LocalRows
import Mathlib.Data.Set.Card.Arithmetic

/-! Avoiding local obstructions for a prescribed family of row tuples. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Sided

open Thresholds.Clean

variable {X : Type*} [Finite X] [Nonempty X] {m s d : ℕ}
  {W : Set (Fin s ↪ Fin m)}

theorem avoid_local (hs : 0 < s) (hd : 0 < d)
    (hW : ∀ (i : Fin s) (x : Fin m), {r : Fin s ↪ Fin m | r ∈ W ∧ r i = x}.ncard ≤ d)
    {B : Set (Fin s → X)} (hb : 4 * (s : ℝ)^2 * d * prob B ≤ 1) :
    ∃ z : Fin m → X, ∀ r ∈ W, (fun i => z (r i)) ∉ B := by
  classical
  let N (r : W) := Finset.univ.filter (fun u : W => overlaps r.val u.val)
  have hN (r : W) : (N r).card ≤ s^2 * d := by
    let A (p : Fin s × Fin s) := {u : Fin s ↪ Fin m | u ∈ W ∧ u p.2 = r.val p.1}
    have hc : Subtype.val '' (N r : Set W) ⊆ ⋃ p, A p := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨i, j, he⟩ := (Finset.mem_filter.mp hu).2
      exact Set.mem_iUnion.mpr ⟨(i, j), u.property, he.symm⟩
    rw [← Set.ncard_coe_finset (N r), ← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine (Set.ncard_le_ncard hc).trans ((Set.ncard_iUnion_le_of_fintype A).trans ?_)
    refine (Finset.sum_le_sum (s := Finset.univ) (fun p _ => hW p.2 (r.val p.1))).trans ?_
    simp [pow_two]
  have hp (r : W) : 4 * ((s^2 * d : ℕ) : ℝ) * prob (rowEvent B r.val) ≤ 1 := by
    rw [row_prob, Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
    exact hb
  have hi (r : W) (J : Finset W) (h : Disjoint J (N r)) :
      ∀ u ∈ J, ¬ overlaps r.val u.val :=
    fun u hu ho => Finset.disjoint_left.mp h hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩)
  obtain ⟨z, hz⟩ := local_lemma (fun r : W => rowEvent B r.val) N (by positivity : 0 < s^2 * d)
    hN hp (fun r J h => row_indep B r.val Subtype.val J (hi r J h))
  exact ⟨z, fun r hr => hz ⟨r, hr⟩⟩

end Thresholds.Sided
