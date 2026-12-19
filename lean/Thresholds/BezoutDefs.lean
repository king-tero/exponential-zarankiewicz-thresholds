import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Filtered coordinate rings and the components relevant to a finite set of leaves. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Bezout
open MvPolynomial

variable {K σ ι : Type*} [Field K]

def piece (I : Ideal (MvPolynomial σ K)) (t : ℕ) :
    Submodule K (MvPolynomial σ K ⧸ I) :=
  (restrictTotalDegree σ K t).map (Ideal.Quotient.mkₐ K I).toLinearMap

def H (I : Ideal (MvPolynomial σ K)) (t : ℕ) : ℕ :=
  Module.finrank K (piece I t)

def generated (I : Ideal (MvPolynomial σ K)) (a : ℕ) : Prop :=
  ∃ G : Finset (MvPolynomial σ K), G.card ≤ a ∧ Ideal.span (G : Set (MvPolynomial σ K)) = I

def target (I : Ideal (MvPolynomial σ K)) (f : ι → MvPolynomial σ K) (F : Finset ι) :
    Ideal (MvPolynomial σ K) :=
  I ⊔ Ideal.span (f '' (F : Set ι))

def relevant (I : Ideal (MvPolynomial σ K)) (S : Finset (Ideal (MvPolynomial σ K))) :
    Set (Ideal (MvPolynomial σ K)) :=
  {p | p ∈ I.minimalPrimes ∧ ∃ s ∈ S, p ≤ s}

def core (I : Ideal (MvPolynomial σ K)) (S : Finset (Ideal (MvPolynomial σ K))) :
    Ideal (MvPolynomial σ K) :=
  sInf (relevant I S)

end Thresholds.Bezout

