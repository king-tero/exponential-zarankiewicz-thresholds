import Thresholds.Isolation
import Thresholds.IsolationCriterion

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Bezout
open MvPolynomial

variable {K σ : Type*} [Field K]

private theorem pointIdeal_injective : Function.Injective (pointIdeal (σ := σ) (K := K)) := by
  intro x y h
  funext i
  have hm : X i - C (y i) ∈ pointIdeal x := by rw [h]; simp
  simpa [sub_eq_zero] using mem_pointIdeal.mp hm

private theorem minimal_eq_image (J : Ideal (MvPolynomial σ K))
    (h : ∀ p ∈ J.minimalPrimes, ∃ x : σ → K, p = pointIdeal x) :
    J.minimalPrimes = pointIdeal '' zeroLocus K J := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, rfl⟩ := h p hp
    refine ⟨x, mem_zeroLocus_iff.mpr ?_, rfl⟩
    intro f hf
    rw [aeval_eq_eval]
    exact mem_pointIdeal.mp (hp.1.2 hf)
  · rintro ⟨x, hx, rfl⟩
    have hJ : J ≤ pointIdeal x := by
      intro f hf
      rw [mem_pointIdeal, ← aeval_eq_eval]
      exact mem_zeroLocus_iff.mp hx f hf
    obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le hJ
    obtain ⟨y, rfl⟩ := h q hq
    exact (pointIdeal_isMaximal y).eq_of_le (pointIdeal_isMaximal x).ne_top hqx ▸ hq

variable [Fintype σ]

theorem finite_of_point_minimal (J : Ideal (MvPolynomial σ K))
    (h : ∀ p ∈ J.minimalPrimes, ∃ x : σ → K, p = pointIdeal x) :
    (zeroLocus K J).Finite := by
  have hm := Ideal.finite_minimalPrimes_of_isNoetherianRing _ J
  rw [minimal_eq_image J h] at hm
  exact hm.of_finite_image pointIdeal_injective.injOn

variable [IsAlgClosed K]

theorem point_minimal_of_finite (J : Ideal (MvPolynomial σ K))
    (hf : (zeroLocus K J).Finite) :
    ∀ p ∈ J.minimalPrimes, ∃ x : σ → K, p = pointIdeal x := by
  intro p hp
  have hle : hf.toFinset.inf pointIdeal ≤ p := by
    refine le_trans ?_ (hp.1.1.radical_le_iff.mpr hp.1.2)
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro f h
    refine mem_vanishingIdeal_iff.mpr fun x hx => ?_
    rw [aeval_eq_eval]
    exact mem_pointIdeal.mp ((Finset.inf_le (f := pointIdeal) (hf.mem_toFinset.mpr hx)) h)
  obtain ⟨x, _, hx⟩ := hp.1.1.inf_le'.mp hle
  exact ⟨x, ((pointIdeal_isMaximal x).eq_of_le hp.1.1.ne_top hx).symm⟩

theorem pointIdeal_mem_minimal_of_finite (J : Ideal (MvPolynomial σ K))
    (hf : (zeroLocus K J).Finite) {x : σ → K} (hx : x ∈ zeroLocus K J) :
    pointIdeal x ∈ J.minimalPrimes := by
  rw [minimal_eq_image J (point_minimal_of_finite J hf)]
  exact Set.mem_image_of_mem pointIdeal hx

theorem ncard_minimal_eq (J : Ideal (MvPolynomial σ K)) (hf : (zeroLocus K J).Finite) :
    J.minimalPrimes.ncard = (zeroLocus K J).ncard := by
  rw [minimal_eq_image J (point_minimal_of_finite J hf)]
  exact Set.ncard_image_of_injective _ pointIdeal_injective

theorem zeros_le_minimal (J : Ideal (MvPolynomial σ K)) (hf : (zeroLocus K J).Finite) :
    (zeroLocus K J).ncard ≤ J.minimalPrimes.ncard :=
  (ncard_minimal_eq J hf).ge

end Thresholds.Bezout
end
