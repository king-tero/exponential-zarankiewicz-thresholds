import Thresholds.Bezout
import Thresholds.BezoutSubst
import Thresholds.BezoutFibres
import Thresholds.BezoutLift

/-! Weighted affine Bézout for distinct isolated points of a finite zero set. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Bezout
open MvPolynomial

variable {K σ ι : Type*} [Field K]

def zeros (f : ι → MvPolynomial σ K) : Set (σ → K) :=
  {x | ∀ i, eval x (f i) = 0}

theorem zeros_eq (f : ι → MvPolynomial σ K) :
    zeros f = zeroLocus K (Ideal.span (Set.range f)) := by
  ext x
  simp [zeros, zeroLocus_span, aeval_eq_eval]

theorem weighted_bezout [IsAlgClosed K] [Fintype σ] [Fintype ι]
    (f : ι → MvPolynomial σ K) (d : ι → ℕ) (w : σ → ℕ)
    (hd : ∀ i, 1 ≤ d i) (hw : ∀ i, 1 ≤ w i) (hf : ∀ i, wdeg w (f i) ≤ d i)
    (hfin : (zeros f).Finite) :
    (zeros f).ncard * ∏ i, w i ≤ ∏ i, d i := by
  choose p hp h using fun i : σ => choose_lift _ (hfin.image (fun x => x i)) (w i) (hw i)
  have hpre := lift_ncard hfin (p := fun i a => (p i).eval a) (w := w) h
  let g := fun i => subst p (f i)
  have he : {x : σ → K | (fun i => (p i).eval (x i)) ∈ zeros f} =
      zeroLocus K (Ideal.span (Set.range g)) := by
    rw [← zeros_eq]
    ext x
    simp only [zeros, Set.mem_ofPred_eq, g, subst_eval]
  dsimp only at hpre
  rw [he] at hpre
  rw [← hpre.2]
  exact bezout_points g d hd (fun i => (subst_degree hp (f i)).trans (hf i)) hpre.1

end Thresholds.Bezout

