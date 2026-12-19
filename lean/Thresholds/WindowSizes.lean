import Thresholds.WindowDefs
import Thresholds.WindowKST
import Thresholds.WindowStep

/-! Cardinality bounds from the lower row cutoff, including a single restriction. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window

variable {X Y : Type*}

theorem rows_step (A : X → Y → Prop) (x : X) (y : {y // A x y}) :
    rows A y.val ≤ rows (step A x) y + 1 := by
  have he : Subtype.val '' {r : {r : X // r ≠ x} | step A x r y} =
      {r | A r y.val} \ {x} := by
    ext r
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨hr,r.property⟩
    · rintro ⟨hr,hne⟩
      exact ⟨⟨r,hne⟩,hr,rfl⟩
  have hc := Set.ncard_image_of_injective {r : {r : X // r ≠ x} | step A x r y}
    Subtype.val_injective
  rw [he, Set.ncard_sdiff_singleton_of_mem (show x ∈ {r | A r y.val} from y.property)] at hc
  unfold rows
  omega

variable [Fintype X] [Fintype Y] {A : X → Y → Prop} {k t n : ℕ} {L z w : ℝ}

theorem card_bound (hk : 1 ≤ k) (hn : 0 < n) (hL : 0 < L) (hw : 0 < w) (hz : 0 < z)
    (hX : Fintype.card X ≤ n) (ht : (t : ℝ) ≤ z*w^k) (h : sparse A k t)
    (hr : ∀ y, (n : ℝ)*w/L + k ≤ rows A y) :
    (Fintype.card Y : ℝ) ≤ z*L^k := by
  have hp : 0 < (n : ℝ)*w/L := by positivity
  have hrow (y : Y) : ((n : ℝ)*w/L)^k ≤ ((rows A y).descFactorial k : ℝ) := by
    have hy : k ≤ rows A y + 1 := by
      exact_mod_cast (show (k : ℝ) ≤ (rows A y : ℝ) + 1 by linarith [hr y])
    have he : (n : ℝ)*w/L ≤ ((rows A y + 1 - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hy, Nat.cast_add, Nat.cast_one]
      linarith [hr y]
    exact (pow_le_pow_left₀ hp.le he k).trans (by exact_mod_cast Nat.pow_sub_le_descFactorial _ _)
  apply le_of_mul_le_mul_right _ (pow_pos hp k)
  calc
    _ = ∑ _ : Y, ((n : ℝ)*w/L)^k := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ y, ((rows A y).descFactorial k : ℝ) := Finset.sum_le_sum fun y _ => hrow y
    _ ≤ (t : ℝ) * (Fintype.card X : ℝ)^k := by exact_mod_cast factorial_bound hk h
    _ ≤ z*w^k*(n : ℝ)^k := mul_le_mul ht (by exact_mod_cast Nat.pow_le_pow_left hX k)
      (by positivity) (by positivity)
    _ = _ := by rw [div_pow, mul_pow]; field_simp

theorem cols_bound (hk : 2 ≤ k) (hn : 0 < n) (hL : 0 < L) (hw : 0 < w) (hz : 0 < z)
    (hX : Fintype.card X ≤ n) (ht : (t : ℝ) ≤ z*w^k) (h : sparse A k t)
    (hr : ∀ y, (n : ℝ)*w/L + k ≤ rows A y) (x : X) :
    (cols A x : ℝ) ≤ z*w*L^(k-1) := by
  classical
  have hk' : 1 ≤ k := by omega
  have h' : sparse (step A x) (k-1) t :=
    step_sparse (by rw [Nat.sub_add_cancel hk']; exact h) x
  have ht' : (t : ℝ) ≤ z*w*w^(k-1) := by
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hk']
    exact ht
  rw [cols, ← Set.fintypeCard_eq_ncard]
  refine card_bound (by omega) hn hL hw (mul_pos hz hw) ((Fintype.card_subtype_le _).trans hX)
    ht' h' ?_
  intro y
  have hy := (Nat.cast_le (α := ℝ)).mpr (rows_step A x y)
  rw [Nat.cast_add, Nat.cast_one] at hy
  rw [Nat.cast_sub hk', Nat.cast_one]
  linarith only [hy, hr y.val]

end Thresholds.Window
