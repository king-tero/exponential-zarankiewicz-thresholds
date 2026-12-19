import Thresholds.BezoutCount
import Thresholds.BezoutRank
import Mathlib.RingTheory.AlgebraicIndependent.Defs

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Bezout
open MvPolynomial

variable {K σ : Type*} [Field K] [Fintype σ] {s : Ideal (MvPolynomial σ K)}
  {n : ℕ} {c : Fin n → σ}

/-- Independent coordinates embed all polynomials of degree at most `t` in those
coordinates into the degree-`t` piece of the coordinate ring. -/
theorem lower_piece
    (hc : AlgebraicIndependent K (fun i => Ideal.Quotient.mk s (X (c i)))) (t : ℕ) :
    (t + n).choose n ≤ H s t := by
  let E := (Ideal.Quotient.mkₐ K s).comp (rename c)
  have hi : Function.Injective E := by
    have he : E = aeval (fun i => Ideal.Quotient.mk s (X (c i))) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]
      change Ideal.Quotient.mk s (rename c (X i)) = _
      rw [rename_X]
    rw [he]
    exact algebraicIndependent_iff_injective_aeval.mp hc
  let F : restrictTotalDegree (Fin n) K t →ₗ[K] piece s t :=
    E.toLinearMap.restrict (by
      intro p hp
      refine ⟨rename c p, (mem_restrictTotalDegree σ t _).mpr ?_, rfl⟩
      exact (totalDegree_rename_le c p).trans ((mem_restrictTotalDegree _ _ _).mp hp))
  have hf : Function.Injective F := by
    intro p q hpq
    exact Subtype.ext (hi (congrArg Subtype.val hpq))
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rw [count_piece, Fintype.card_fin] at h
  exact h

end Thresholds.Bezout

