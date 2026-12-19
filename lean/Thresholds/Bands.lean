import Thresholds.WeightProduct
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Thresholds

open Finset
variable {σ α : Type*} [Fintype σ] [Fintype α]

def upTo (w : σ → ℝ) (t : ℝ) := Fintype.card {j // w j ≤ t}

theorem complementary_count (w : σ → ℝ) (t : ℝ) :
    upTo w t + Fintype.card {j // t < w j} = Fintype.card σ := by
  unfold upTo
  rw [Fintype.card_subtype, Fintype.card_subtype, ← card_univ]
  simpa only [not_le] using
    (card_filter_add_card_filter_not (s := univ) (fun j => w j ≤ t))

theorem band_count (w : σ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    upTo w t + Fintype.card {j // t < w j ∧ w j ≤ 2*t} = upTo w (2*t) := by
  unfold upTo
  rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
  have h := card_filter_add_card_filter_not (s := univ.filter (fun j => w j ≤ 2*t))
    (fun j => w j ≤ t)
  rw [filter_filter, filter_filter] at h
  have heq : (fun j => w j ≤ 2 * t ∧ w j ≤ t) = fun j => w j ≤ t := by
    funext j
    exact propext ⟨And.right, fun hl => ⟨by linarith, hl⟩⟩
  have heq' : (fun j => w j ≤ 2 * t ∧ ¬ w j ≤ t) = fun j => t < w j ∧ w j ≤ 2 * t := by
    funext j
    simp [and_comm]
  simpa only [heq, heq'] using h

private theorem count_list (w : σ → ℝ) (t : ℝ) :
    weightCount ((univ : Finset σ).toList.map w) t = upTo w t := by
  classical
  rw [weightCount, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((nodup_toList _).filter _),
      List.toFinset_filter, toList_toFinset, upTo, Fintype.card_subtype]
  simp

/-- The count surplus without truncating negative differences. -/
def weightGap (s : ℕ) (w : σ → ℝ) (d : α → ℝ) (t : ℝ) : ℤ :=
  (upTo w t : ℤ) - upTo d t - if 1 ≤ t then (s : ℤ) else 0

theorem product_of_weight_gaps {s : ℕ} {w : σ → ℝ} {d : α → ℝ}
    (hcard : Fintype.card σ = Fintype.card α + s)
    (hw : ∀ j, 0 < w j) (hd : ∀ i, 0 < d i)
    (hdom : ∀ t, 0 < t → 0 ≤ weightGap s w d t)
    (hpair : ∀ t, 1 / 2 ≤ t → t < 1 →
      (s : ℤ) - 1 ≤ weightGap s w d t + weightGap s w d (2 * t)) :
    (2 : ℝ) ^ (s - 1) ≤ (∏ i, d i) / (∏ j, w j) := by
  rw [← prod_map_toList, ← prod_map_toList]
  apply weightProductRatio
  · simpa using hcard
  · intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact hw j
  · intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact hd j
  · simpa only [weightSurplus, count_list, weightGap] using hdom
  · simpa only [weightSurplus, count_list, weightGap] using hpair

end Thresholds
end
