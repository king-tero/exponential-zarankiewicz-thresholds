import Thresholds.FilteredBase
import Thresholds.FilteredStep

/-! A weighted replacement for the argument at infinity. Variables of weight
zero are allowed, and their images are included in the coefficient algebra. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo

open MvPolynomial

variable {K D σ ι : Type*} [Field K] [CommRing D] [Algebra K D] [Fintype σ] [Fintype ι]

theorem filtered_finite (w : σ → ℕ) (d : ι → ℕ) (f : ι → MvPolynomial σ K)
    (hd : ∀ i, 0 < d i) (hf : ∀ i, weightedTotalDegree w (f i) ≤ d i)
    (φ : MvPolynomial σ K →ₐ[K] D) (hs : Function.Surjective φ) (A : Subalgebra K D)
    (hz : ∀ i, w i = 0 → φ (X i) ∈ A) (ha : ∀ i, φ (f i) ∈ A)
    (hr : ∀ i, 0 < w i → X i ∈
      (Ideal.span (Set.range fun j => weightedHomogeneousComponent w (d j) (f j))).radical) :
    Module.Finite A D := by
  classical
  obtain ⟨S, hS, hb⟩ := filtered_base w _ φ A hz hr
  let V := Submodule.span A S
  let W := V.restrictScalars K
  have hv (i : ι) (x : D) (hx : x ∈ W) : φ (f i) * x ∈ W :=
    V.smul_mem (⟨φ (f i), ha i⟩ : A) hx
  have main (n : ℕ) (p : MvPolynomial σ K) (h : weightedTotalDegree w p ≤ n) : φ p ∈ W := by
    induction n using Nat.strong_induction_on generalizing p with
    | h n ih =>
      rw [p.as_sum, map_sum]
      apply W.sum_mem
      intro m hm
      by_cases ht : monomial m (p.coeff m) ∈
          Ideal.span (Set.range fun j => weightedHomogeneousComponent w (d j) (f j))
      · rcases Nat.eq_zero_or_pos (Finsupp.weight w m) with h0 | hpos
        · exact hb m _ (Or.inr h0)
        apply filtered_step w d f hd hf φ W hv hpos (isWeightedHomogeneous_monomial w m _ rfl) ht
        intro g hg
        exact ih _ (hg.trans_le ((le_weightedTotalDegree w hm).trans h)) g le_rfl
      · exact hb m _ (Or.inl ht)
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨S, hS, eq_top_iff.mpr fun y _ => ?_⟩
  obtain ⟨p, rfl⟩ := hs y
  exact main _ p le_rfl

end Thresholds.Geo

