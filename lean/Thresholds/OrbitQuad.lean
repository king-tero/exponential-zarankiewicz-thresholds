import Thresholds.QuadBasis
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.GoingUp

/-! Quadratic restriction rank from independent coordinates on the components. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Quad

open MvPolynomial

/-- Going up lifts a finite chain of primes, preserving its length. -/
private theorem lift_prime_chain {R : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] [FaithfulSMul R S] [Algebra.IsIntegral R S]
    (s : LTSeries (PrimeSpectrum R)) :
    ∃ t : LTSeries (PrimeSpectrum S), t.length = s.length ∧
      t.last.asIdeal.under R = s.last.asIdeal := by
  induction s using RelSeries.inductionOn' with
  | singleton p =>
    obtain ⟨q, _, hq, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal (⊥ : Ideal S)
      (by simp [← RingHom.ker_eq_comap_bot])
    exact ⟨RelSeries.singleton _ ⟨q, hq⟩, rfl, by simpa using he⟩
  | snoc s p hp ih =>
    obtain ⟨t, ht, he⟩ := ih
    have hlt : t.last.asIdeal.under R < p.asIdeal :=
      he.trans_lt (show s.last.asIdeal < p.asIdeal from hp)
    obtain ⟨q, hq, hpr, hq'⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal t.last.asIdeal hlt.le
    have hs : t.last.asIdeal < q := lt_of_le_of_ne hq fun h =>
      hlt.ne ((congrArg (Ideal.under R) h).trans hq')
    refine ⟨t.snoc ⟨q, hpr⟩ hs, ?_, ?_⟩
    · rw [RelSeries.snoc_length, RelSeries.snoc_length, ht]
    · rw [RelSeries.last_snoc, RelSeries.last_snoc]
      exact hq'

/-- The size of an independent family in an affine domain is bounded by its
Krull dimension, by Noether normalization and going up. -/
theorem krullDim_of_independent {K D : Type*} [Field K] [CommRing D] [IsDomain D]
    [Algebra K D] [Algebra.FiniteType K D] {u : ℕ} {y : Fin u → D}
    (hy : AlgebraicIndependent K y) : (u : WithBot ℕ∞) ≤ ringKrullDim D := by
  obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg K D
  algebraize [g.toRingHom]
  have : FaithfulSMul (MvPolynomial (Fin s) K) D :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have hb := (IsTranscendenceBasis.mvPolynomial (Fin s) K).algebraMap_comp (A := D)
  have hus : u ≤ s := by
    have hu := hy.lift_cardinalMk_le_trdeg
    rw [← hb.lift_cardinalMk_eq_trdeg] at hu
    simpa using hu
  have hd : (s : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin s) K) := by
    simpa [ringKrullDim_eq_zero_of_field] using
      ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := K) (Fin s)
  obtain ⟨t, ht⟩ := Order.le_krullDim_iff.mp hd
  obtain ⟨t', ht', _⟩ := lift_prime_chain D t
  exact (Nat.cast_le.mpr hus).trans (Order.le_krullDim_iff.mpr ⟨t', ht'.trans ht⟩)

/-- Componentwise algebraic independence suffices for the quadratic rank bound. -/
theorem quadratic_rank_of_coords {K σ : Type*} [Field K] [Infinite K] [Fintype σ]
    {V : Set (σ → K)} {u : ℕ}
    (h : ∀ x ∈ V, ∃ A ⊆ V, x ∈ A ∧ (vanishingIdeal K A).IsPrime ∧
      ∃ c : Fin u → σ, AlgebraicIndependent K (fun i (a : A) => a.val (c i))) :
    Set.finrank K V * (u + 1) ≤ 2 * Set.finrank K (Set.range (mon V)) := by
  apply quadratic_rank_of_krullDim
  intro x hx
  obtain ⟨A, hA, hpt, hprime, c, hc⟩ := h x hx
  refine ⟨A, hA, hpt, hprime, ?_⟩
  let φ := Ideal.Quotient.mkₐ K (vanishingIdeal K A)
  apply krullDim_of_independent (K := K) (y := fun i => φ (X (c i)))
  apply algebraicIndependent_iff.mpr
  intro P hP
  have hz : φ (rename c P) = 0 := by
    rw [← aeval_X_left_apply (rename c P), aeval_rename, comp_aeval_apply]
    exact hP
  have hm : rename c P ∈ vanishingIdeal K A := Ideal.Quotient.eq_zero_iff_mem.mp hz
  apply (independent_coordinates_iff A c).mp hc P
  intro a ha
  have he := mem_vanishingIdeal_iff.mp hm a ha
  rw [aeval_rename, aeval_eq_eval] at he
  exact he

end Thresholds.Quad
