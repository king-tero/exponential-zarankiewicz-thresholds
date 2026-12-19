import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Quad
open MvPolynomial
variable {K τ σ : Type*} [Field K] [Fintype τ] [Fintype σ]

omit [Fintype σ] in
/-- Linear substitutions commute with polynomial evaluation at every point. -/
private theorem substitution (e : (τ → K) →ₗ[K] (σ → K)) :
    ∃ φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K,
      ∀ (x : τ → K) (p : MvPolynomial σ K), aeval x (φ p) = aeval (e x) p := by
  classical
  let f (i : σ) : MvPolynomial τ K := ∑ j, X j * C (e (Pi.single j 1) i)
  refine ⟨aeval f, fun x p => ?_⟩
  have he : (aeval x).comp (aeval f) = aeval (e x) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    simp only [f, map_sum, map_mul, aeval_X, aeval_C]
    have h : (∑ j, x j • (Pi.single j 1 : τ → K)) = x := by
      simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using
        (show (∑ j, (Pi.single j (x j) : τ → K)) = x from Finset.univ_sum_single x)
    conv_rhs => rw [← h, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  exact DFunLike.congr_fun he p

/-- Restriction along an injective linear map gives the same coordinate ring on
the preimage of a subset of its range. In particular, the preimage of a component
has prime vanishing ideal and at least the original Krull dimension. -/
theorem transport_component (e : (τ → K) →ₗ[K] (σ → K)) (hi : Function.Injective e)
    {A : Set (σ → K)} (hr : A ⊆ LinearMap.range e) (hp : (vanishingIdeal K A).IsPrime) :
    (vanishingIdeal K (e ⁻¹' A)).IsPrime ∧
    ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K A) ≤
      ringKrullDim (MvPolynomial τ K ⧸ vanishingIdeal K (e ⁻¹' A)) := by
  have hleft : ∀ x, e.leftInverse (e x) = x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi)
  have hright : ∀ x ∈ A, e (e.leftInverse x) = x := by
    intro x hx
    obtain ⟨y, rfl⟩ := hr hx
    rw [hleft]
  obtain ⟨φ, hφ⟩ := substitution e.leftInverse
  obtain ⟨ψ, hψ⟩ := substitution e
  let F := (Ideal.Quotient.mk (vanishingIdeal K A)).comp φ.toRingHom
  have hker : RingHom.ker F = vanishingIdeal K (e ⁻¹' A) := by
    ext p
    unfold F
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
    change (∀ x ∈ A, aeval x (φ p) = 0) ↔ _
    constructor
    · intro h y hy
      simpa only [hφ, hleft] using h (e y) hy
    · intro h x hx
      rw [hφ]
      exact h (e.leftInverse x) (by rw [Set.mem_preimage, hright x hx]; exact hx)
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨ψ p, Ideal.Quotient.eq.mpr ?_⟩
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    change aeval x (φ (ψ p) - p) = 0
    rw [map_sub, hφ, hψ, hright x hx, sub_self]
  rw [← hker]
  exact ⟨RingHom.ker_isPrime F,
    (ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)).symm.le⟩

end Thresholds.Quad

