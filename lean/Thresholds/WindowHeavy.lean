import Thresholds.WindowLow
import Thresholds.WindowScale
import Thresholds.WindowKST
import Thresholds.WindowSizes

/-! Total mass above twice the mean scale, and the number above both cutoffs. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window

open scoped Classical

variable {X Y : Type*}

def heavy (A : X → Y → Prop) (n : ℕ) (w : ℝ) : Set X :=
  {x | 2*n*w < (cols A x : ℝ)}

variable [Fintype X] [Fintype Y] {A : X → Y → Prop} {s n t : ℕ} {w L : ℝ}

theorem heavy_sum (hs : 1 ≤ s) (hn : 0 < n) (hw : 0 < w) (hY : Fintype.card Y = n)
    (ht : (t : ℝ) ≤ n*w^s) (h : sparse A s t) :
    ∑ x ∈ (heavy A n w).toFinset, (cols A x : ℝ) ≤ 2*s*n := by
  let U := (heavy A n w).toFinset
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmean := scaled_mean hs hn' hw hn'.le ht
  rw [div_self hn'.ne', Real.one_rpow, mul_one] at hmean
  have hu := sum_bound hs h U
  rw [hY, mul_assoc (U.card : ℝ)] at hu
  have hlo : ∑ _ ∈ U, 2*(n : ℝ)*w ≤ ∑ x ∈ U, (cols A x : ℝ) := by
    refine Finset.sum_le_sum fun x hx => le_of_lt ?_
    exact (Set.mem_toFinset (s := heavy A n w) (a := x)).mp hx
  rw [Finset.sum_const, nsmul_eq_mul] at hlo
  change ∑ x ∈ U, (cols A x : ℝ) ≤ _
  linarith only [hu, hlo, mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg U.card)]

theorem large_card (hs : 1 ≤ s) (hn : 0 < n) (hL : 0 < L) (hw : 0 < w)
    (hY : Fintype.card Y = n) (ht : (t : ℝ) ≤ n*w^s) (h : sparse A s t) :
    ((large A n w L).ncard : ℝ) ≤ 2*s*L := by
  have hsub : large A n w L ⊆ heavy A n w := fun _ hx => hx.1
  apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ)/L by positivity)
  calc
    _ = ∑ _ ∈ (large A n w L).toFinset, (n : ℝ)/L := by
      rw [Finset.sum_const, nsmul_eq_mul, Set.toFinset_card, Set.fintypeCard_eq_ncard]
    _ ≤ ∑ x ∈ (large A n w L).toFinset, (cols A x : ℝ) := by
      exact Finset.sum_le_sum fun _ hx => (Set.mem_toFinset.mp hx).2.le
    _ ≤ ∑ x ∈ (heavy A n w).toFinset, (cols A x : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Set.toFinset_subset_toFinset.mpr hsub)
        fun _ _ _ => Nat.cast_nonneg _
    _ ≤ 2*s*n := heavy_sum hs hn hw hY ht h
    _ = _ := by rw [mul_assoc _ L, mul_div_cancel₀ _ hL.ne']

end Thresholds.Window
