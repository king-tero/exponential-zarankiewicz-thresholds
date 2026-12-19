import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.AlgebraMap

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Bezout
open MvPolynomial

variable {K σ : Type*} [Field K]

/-- Weighted total degree, with degree zero assigned to the zero polynomial. -/
def wdeg (w : σ → ℕ) (f : MvPolynomial σ K) : ℕ :=
  weightedTotalDegree w f

/-- Substitute `p i` in the single variable `X i` for each coordinate `i`. -/
def subst (p : σ → Polynomial K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun i => Polynomial.aeval (X i) (p i)

private theorem totalDegree_aeval_X (i : σ) (g : Polynomial K) :
    (Polynomial.aeval (X i : MvPolynomial σ K) g).totalDegree ≤ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine totalDegree_finsetSum_le fun j hj => (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

/-- Univariate substitutions of the prescribed degrees convert the weighted bound
into an ordinary total degree bound. -/
theorem subst_degree {w : σ → ℕ} {p : σ → Polynomial K}
    (hp : ∀ i, (p i).natDegree = w i) (f : MvPolynomial σ K) :
    (subst p f).totalDegree ≤ wdeg w f := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => le_trans ?_ (le_weightedTotalDegree w hm)
  rw [subst, aeval_monomial, algebraMap_eq, C_mul']
  refine (totalDegree_smul_le _ _).trans ?_
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((totalDegree_aeval_X i (p i)).trans_eq
    (hp i)))

theorem subst_eval (p : σ → Polynomial K) (f : MvPolynomial σ K) (x : σ → K) :
    eval x (subst p f) = eval (fun i => (p i).eval (x i)) f := by
  have he : (aeval x).comp (subst p) = aeval (fun i => (p i).eval (x i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, subst, aeval_X, aeval_X, ← Polynomial.aeval_algHom_apply,
      aeval_X, Polynomial.coe_aeval_eq_eval]
  rw [← aeval_eq_eval, ← aeval_eq_eval]
  exact DFunLike.congr_fun he f

end Thresholds.Bezout
end

