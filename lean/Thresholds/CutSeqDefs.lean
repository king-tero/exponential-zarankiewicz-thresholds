import Thresholds.CoordDim
import Thresholds.Sequential

/-! Prefix ideals and incidences between a new equation and an old component. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo
open MvPolynomial

variable {K σ : Type*} [Field K] {A : ℕ → Type*} {n : ℕ}

def stage (I : Ideal (MvPolynomial σ K)) (g : ∀ i, A i → MvPolynomial σ K)
    (x : (i : Fin n) → A i) : Ideal (MvPolynomial σ K) :=
  I ⊔ Ideal.span (Set.range (fun i : Fin n => g i (x i)))

def incident (I : Ideal (MvPolynomial σ K)) (g : ∀ i, A i → MvPolynomial σ K)
    (E : ℕ → Ideal (MvPolynomial σ K) → Prop)
    (i : ℕ) (x : (j : Fin i) → A j) : Set (A i) :=
  {a | ∃ p ∈ (stage I g x).minimalPrimes, E i p ∧ g i a ∈ p}

end Thresholds.Geo

