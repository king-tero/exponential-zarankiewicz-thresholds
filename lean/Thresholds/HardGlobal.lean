import Thresholds.HardDefs
import Thresholds.HardWeights

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Hard

variable {X : Type*}

/-- Discard vertices of high degree in U, then restrict degrees to the retained set. -/
theorem trim (G : SimpleGraph X) (U : Finset X) {D : ℝ} (hD : 0 < D)
    (h : 2 * volume G U ≤ D * U.card) :
    ∃ Y ⊆ U, U.card ≤ 2 * Y.card ∧ ∀ x ∈ Y, ((neigh G Y x).card : ℝ) ≤ D := by
  classical
  let B := U.filter fun x => D < ((neigh G U x).card : ℝ)
  have hB : B ⊆ U := Finset.filter_subset _ _
  have hv : (B.card : ℝ) * D ≤ volume G U := by
    unfold volume
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => Nat.cast_nonneg _)
    exact Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2.le
  have hc : 2 * B.card ≤ U.card := by
    have h' : 2 * (B.card : ℝ) ≤ U.card := by
      apply le_of_mul_le_mul_left _ hD
      linarith only [hv, h]
    exact_mod_cast h'
  refine ⟨U \ B, Finset.sdiff_subset, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hB]
    omega
  intro x hx
  obtain ⟨hxU, hxB⟩ := Finset.mem_sdiff.mp hx
  have hbound : ((neigh G U x).card : ℝ) ≤ D :=
    le_of_not_gt fun hgt => hxB (Finset.mem_filter.mpr ⟨hxU, hgt⟩)
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _
    Finset.sdiff_subset))) hbound

private theorem neigh_sum (G : SimpleGraph X) (Y : Finset X) (f : X → ℝ) :
    (∑ x ∈ Y, ∑ y ∈ neigh G Y x, f y) = ∑ y ∈ Y, ((neigh G Y y).card : ℝ) * f y := by
  calc
    _ = ∑ y ∈ Y, ∑ _ ∈ neigh G Y y, f y := by
      simp only [neigh, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      rw [G.adj_comm x y]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- Sum the local inequalities, using the degree bound for the contribution
from neighbours. The weighted mean size is bounded by the largest stable set. -/
theorem global_bound [DecidableEq X] (G : SimpleGraph X) (Y : Finset X) {a b D : ℝ}
    (ha : 0 < a) (_hb : 0 < b) (hD : 0 < D)
    (hdeg : ∀ x ∈ Y, ((neigh G Y x).card : ℝ) ≤ D)
    (hloc : ∀ x ∈ Y, b * Z G Y a ≤ 8 * (D * load G Y a x +
      ∑ y ∈ neigh G Y x, load G Y a y)) :
    ∃ I ∈ family G Y, b * (Y.card : ℝ) ≤ 16 * D * I.card := by
  have hn : (∑ y ∈ Y, ((neigh G Y y).card : ℝ) * load G Y a y) ≤ D * total G Y a := by
    rw [total, Finset.mul_sum]
    exact Finset.sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_right (hdeg y hy) (load_nonneg G Y ha y)
  have hsum := Finset.sum_le_sum hloc
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, neigh_sum] at hsum
  have hex : (family G Y).Nonempty :=
    ⟨∅, (mem_family G).mpr ⟨Finset.empty_subset _, by simp [stable]⟩⟩
  obtain ⟨I, hI, hmax⟩ := (family G Y).exists_max_image Finset.card hex
  have hmean : total G Y a ≤ (I.card : ℝ) * Z G Y a := by
    rw [total_eq, Z, Finset.mul_sum]
    exact Finset.sum_le_sum fun J hJ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmax J hJ)) (by positivity)
  refine ⟨I, hI, ?_⟩
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (Z_bounds G Y ha).1)
  calc
    _ ≤ 16 * D * total G Y a := by
      unfold total at hn ⊢
      linarith only [hsum, hn]
    _ ≤ 16 * D * ((I.card : ℝ) * Z G Y a) :=
      mul_le_mul_of_nonneg_left hmean (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

end Thresholds.Hard
