import Thresholds.MultiInduction

/-! Below the extension threshold, each degree contributes at most the
falling factorial at s-1. Larger degrees are charged to the s-th moment. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi

theorem overflow {X : Type} [Fintype X] {s b N : ℕ} (hs : 0 < s) (hb : b ≤ s)
    (hc : Fintype.card X ≤ N) (f : X → ℕ) :
    (∑ x, (f x).descFactorial b) ≤ (s-1).descFactorial b * N + ∑ x, (f x).descFactorial s := by
  have bound (x : X) :
      (f x).descFactorial b ≤ (s-1).descFactorial b + (f x).descFactorial s := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rcases le_or_gt (f x) k with hx | hx
    · exact (Nat.descFactorial_le b hx).trans (Nat.le_add_right _ _)
    refine le_trans ?_ (Nat.le_add_left _ _)
    rw [← Nat.descFactorial_mul_descFactorial hb]
    exact Nat.le_mul_of_pos_left _ (Nat.descFactorial_pos.mpr (Nat.sub_le_sub_right hx b))
  refine (Finset.sum_le_sum (s := Finset.univ) fun x _ => bound x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _

theorem overflow_count {r n : ℕ} (u : Fin (r+1) → ℕ) (a : ℕ) {s : ℕ}
    (hs : 0 < s) (hb : u 0 ≤ s) (H : App.Host n) :
    count (box u a) H ≤ (s-1).descFactorial (u 0) * n^volume (tail u) a +
      count (extend (box (tail u) a) s) H := by
  classical
  rw [peel, degree_count, degree_count]
  refine overflow hs hb ?_ (degree (box (tail u) a) H)
  rw [Fintype.card_embedding_eq, Fintype.card_fin, ← Nat.card_eq_fintype_card, vertices]
  exact Nat.descFactorial_le_pow _ _

end Thresholds.Multi
