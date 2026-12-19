import Thresholds.WindowLow
import Thresholds.WindowHit
import Thresholds.WindowHeavy

/-! The cost of tuples meeting a low column at a row below one of the two cutoffs. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window

open scoped Classical

variable {X Y : Type*} {A : X → Y → Prop} {s n t a : ℕ} {w L : ℝ}

theorem cols_part_le [Finite Y] (A : X → Y → Prop) (V : Set Y) (x : X) :
    cols (part A V) x ≤ cols A x :=
  Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hy => hy) Subtype.val_injective.injOn

private theorem cost_bound {U : Finset X} {V : Set Y} {D M : ℝ}
    (ha : 1 ≤ a) (hd : 0 ≤ D) (hD : ∀ x ∈ U, (cols A x : ℝ) ≤ D)
    (hM : ∑ x ∈ U, (cols (part A V) x : ℝ) ≤ M) :
    ∑ x ∈ U, ((a * cols (part A V) x * (cols A x)^(a-1) : ℕ) : ℝ) ≤
      (a : ℝ)*D^(a-1)*M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ (a : ℝ)*D^(a-1)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (hD x hx) _)
      (Nat.cast_pos.mpr ha).le) (Nat.cast_nonneg _)

variable [Fintype X] [Fintype Y]

private theorem part_mass (A : X → Y → Prop) (V : Set Y) {D : ℝ}
    (hd : 0 ≤ D) (hY : Fintype.card Y = n) (hv : ∀ y ∈ V, (rows A y : ℝ) ≤ D) :
    ∑ x, (cols (part A V) x : ℝ) ≤ n*D := by
  rw [← Nat.cast_sum, part_sum, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ V.toFinset, D :=
      Finset.sum_le_sum fun y hy => hv y (Set.mem_toFinset.mp hy)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq hY)) hd

theorem small_cost (ha : 1 ≤ a) (hs : 1 ≤ s) (hn : 0 < n) (hL : 0 < L) (hw : 0 < w)
    (hY : Fintype.card Y = n) (ht : (t : ℝ) ≤ n*w^s) (h : sparse A s t) :
    (cost A a (large A n w L)ᶜ (high A n s w L)ᶜ : ℝ) ≤
      (a : ℝ)*(2*n*w)^(a-1)*(n*(n*w/L+s)) + a*((n : ℝ)/L)^(a-1)*(2*s*n) := by
  let V := (high A n s w L)ᶜ
  rw [cost, Nat.cast_sum, ← Finset.sum_filter_not_add_sum_filter _ (fun x => x ∈ heavy A n w)]
  refine add_le_add (cost_bound ha (by positivity) ?_ ?_) (cost_bound ha (by positivity) ?_ ?_)
  · exact fun _ hx => le_of_not_gt (Finset.mem_filter.mp hx).2
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
    exact part_mass A V (by positivity) hY (fun _ hy => le_of_not_ge hy)
  · intro x hx
    obtain ⟨hu, hx⟩ := Finset.mem_filter.mp hx
    have hU (U : Set X) : x ∈ U.toFinset → x ∈ U := Set.mem_toFinset.mp
    exact le_of_not_gt fun hl => hU _ hu ⟨hx, hl⟩
  · refine le_trans (Finset.sum_le_sum fun x _ => Nat.cast_le.mpr (cols_part_le A V x)) ?_
    refine le_trans ?_ (heavy_sum hs hn hw hY ht h)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
    exact fun _ hx => Set.mem_toFinset.mpr (Finset.mem_filter.mp hx).2

end Thresholds.Window
