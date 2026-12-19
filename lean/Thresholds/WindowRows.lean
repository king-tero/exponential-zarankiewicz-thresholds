import Thresholds.WindowSwap

/-! Falling factorial moments of common neighbours in a prescribed set of rows. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window

theorem row_moment {X Y : Type*} [Fintype X] [Fintype Y] {A : X → Y → Prop} {s t : ℕ}
    (h : sparse A s t) (U : Set X) (a : ℕ) :
    ∑ g : Fin a ↪ Y, (common A g ∩ U).ncard.descFactorial s ≤ U.ncard^s * t^a := by
  classical
  let B (x : U) := A x.val
  have hs : sparse B s t := fun f => h (f.trans (Function.Embedding.subtype _))
  have hb := count_sparse hs a
  rw [count_columns, Set.fintypeCard_eq_ncard] at hb
  refine le_of_eq_of_le (Finset.sum_congr rfl ?_) hb
  intro g _
  have he := Set.image_preimage_eq_inter_range (f := (Subtype.val : U → X)) (t := common A g)
  rw [Subtype.range_coe] at he
  rw [← he, Set.ncard_image_of_injective _ Subtype.val_injective]
  rfl

theorem excess (m : ℕ) {s : ℕ} (hs : 1 ≤ s) : m ≤ s-1 + m.descFactorial s := by
  have h := (Nat.le_self_pow (Nat.ne_of_gt hs) _).trans (Nat.pow_sub_le_descFactorial m s)
  omega

end Thresholds.Window
