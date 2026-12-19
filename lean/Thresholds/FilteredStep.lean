import Thresholds.BezoutSubst
import Mathlib.RingTheory.Ideal.Operations

/-! Reduction of a weighted homogeneous relation to lower weights. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo

open MvPolynomial

variable {K D σ ι : Type*} [Field K] [CommRing D] [Algebra K D]

/-- Write the weighted decomposition as a finite sum through any degree bound. -/
private theorem weighted_decomposition (w : σ → ℕ) (g : MvPolynomial σ K) {d : ℕ}
    (hg : weightedTotalDegree w g ≤ d) :
    ∑ j ∈ Finset.range (d + 1), weightedHomogeneousComponent w j g = g := by
  have hs : Function.support (fun j ↦ weightedHomogeneousComponent w j g) ⊆
      (Finset.range (d + 1) : Set ℕ) := by
    intro j hj
    apply Finset.mem_range.mpr
    by_contra! h
    exact hj (weightedHomogeneousComponent_eq_zero j g (hg.trans_lt h))
  exact (finsum_eq_sum_of_support_subset _ hs).symm.trans (sum_weightedHomogeneousComponent w g)

private theorem homogeneous_degree_le {w : σ → ℕ} {g : MvPolynomial σ K} {m : ℕ}
    (hg : g.IsWeightedHomogeneous w m) : weightedTotalDegree w g ≤ m :=
  Finset.sup_le fun _ h ↦ (hg (mem_support_iff.mp h)).le

/-- When the multiplier has weight m and the leading part has weight d,
only weight m + d survives. The other terms of the full generator lie below it. -/
private theorem filtered_term {w : σ → ℕ} {d m n : ℕ} {f g : MvPolynomial σ K}
    (hd : 0 < d) (hf : weightedTotalDegree w f ≤ d)
    (φ : MvPolynomial σ K →ₐ[K] D) (V : Submodule K D)
    (hv : ∀ x ∈ V, φ f * x ∈ V) (hn : 0 < n)
    (hprev : ∀ a, weightedTotalDegree w a < n → φ a ∈ V)
    (hg : g.IsWeightedHomogeneous w m) :
    φ (weightedHomogeneousComponent w n (g * weightedHomogeneousComponent w d f)) ∈ V := by
  have htop := hg.mul (weightedHomogeneousComponent_isWeightedHomogeneous d f)
  by_cases he : n = m + d
  · subst n
    rw [htop.weightedHomogeneousComponent_same]
    have hprod : φ (g * f) ∈ V := by
      rw [mul_comm, map_mul]
      exact hv _ (hprev _ ((homogeneous_degree_le hg).trans_lt (Nat.lt_add_of_pos_right hd)))
    have hlow : φ (g * ∑ j ∈ Finset.range d, weightedHomogeneousComponent w j f) ∈ V := by
      rw [Finset.mul_sum, map_sum]
      apply V.sum_mem
      intro j hj
      apply hprev
      have hgj := hg.mul (weightedHomogeneousComponent_isWeightedHomogeneous j f)
      exact (homogeneous_degree_le hgj).trans_lt (Nat.add_lt_add_left (Finset.mem_range.mp hj) m)
    apply (V.add_mem_iff_right hlow).mp
    rw [← map_add, ← mul_add, ← Finset.sum_range_succ, weighted_decomposition w f hf]
    exact hprod
  · rw [htop.weightedHomogeneousComponent_ne n he]
    apply hprev
    rw [weightedTotalDegree_zero]
    exact hn

/-- If the top parts generate a homogeneous element p of weight n, the
stability of V under the original generators and the induction hypothesis
through all lower weights force the image of p to belong to V. -/
theorem filtered_step [Fintype ι] (w : σ → ℕ) (d : ι → ℕ) (f : ι → MvPolynomial σ K)
    (hd : ∀ i, 0 < d i) (hf : ∀ i, weightedTotalDegree w (f i) ≤ d i)
    (φ : MvPolynomial σ K →ₐ[K] D) (V : Submodule K D)
    (hv : ∀ i, ∀ x ∈ V, φ (f i) * x ∈ V) {n : ℕ} (hn : 0 < n)
    {p : MvPolynomial σ K} (hp : p.IsWeightedHomogeneous w n)
    (hm : p ∈ Ideal.span (Set.range fun i ↦ weightedHomogeneousComponent w (d i) (f i)))
    (hprev : ∀ g, weightedTotalDegree w g < n → φ g ∈ V) :
    φ p ∈ V := by
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  rw [← hp.weightedHomogeneousComponent_same, ← hg, map_sum, map_sum]
  apply V.sum_mem
  intro i _
  rw [← weighted_decomposition w (g i) le_rfl, Finset.sum_mul, map_sum, map_sum]
  apply V.sum_mem
  intro m _
  exact filtered_term (hd i) (hf i) φ V (hv i) hn hprev
    (weightedHomogeneousComponent_isWeightedHomogeneous m (g i))

end Thresholds.Geo
