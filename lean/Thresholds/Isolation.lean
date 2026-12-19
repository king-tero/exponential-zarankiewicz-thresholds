import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic

set_option autoImplicit false
set_option warningAsError true

open MvPolynomial
open scoped Classical

noncomputable section
namespace Thresholds

variable {K σ ι τ : Type*} [Field K]

/-- The ideal of polynomials vanishing at the specified point. -/
def pointIdeal (p : σ → K) : Ideal (MvPolynomial σ K) := RingHom.ker (eval p)

@[simp] theorem mem_pointIdeal {p : σ → K} {f : MvPolynomial σ K} :
    f ∈ pointIdeal p ↔ eval p f = 0 := RingHom.mem_ker

instance pointIdeal_isMaximal (p : σ → K) : (pointIdeal p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (eval p) fun a => ⟨C a, eval_C a⟩

/-- Freeze only the variables in `S`. All other variables remain indeterminates. -/
private def freezeAt (p : σ → K) (S : Finset σ) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun i => if i ∈ S then C (p i) else X i

private instance freezeAt_ker_isPrime (p : σ → K) (S : Finset σ) :
    (RingHom.ker (freezeAt p S)).IsPrime := RingHom.ker_isPrime _

private theorem freezeAt_ker_mono (p : σ → K) {S T : Finset σ} (h : S ⊆ T) :
    RingHom.ker (freezeAt p S) ≤ RingHom.ker (freezeAt p T) := by
  have hcomp : (freezeAt p T).comp (freezeAt p S) = freezeAt p T := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i ∈ S
    · simp [freezeAt, hi, h hi]
    · simp [freezeAt, hi]
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← hcomp, AlgHom.comp_apply, hf, map_zero]

private theorem freezeAt_ker_lt_insert (p : σ → K) {S : Finset σ} {i : σ} (hi : i ∉ S) :
    RingHom.ker (freezeAt p S) < RingHom.ker (freezeAt p (insert i S)) := by
  refine lt_of_le_not_ge (freezeAt_ker_mono p (Finset.subset_insert i S)) ?_
  intro h
  have hfixed : X i - C (p i) ∈ RingHom.ker (freezeAt p (insert i S)) := by
    simp [RingHom.mem_ker, freezeAt]
  have hfree := RingHom.mem_ker.mp (h hfixed)
  have hcontra := congrArg (eval fun j => p j + 1) hfree
  simp [freezeAt, hi] at hcontra

private theorem card_le_height_freezeAt (p : σ → K) (S : Finset σ) :
    (S.card : ℕ∞) ≤ (RingHom.ker (freezeAt p S)).height := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left ih 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (freezeAt_ker_lt_insert p hi))

/-- Specializing one coordinate at a time gives a chain of primes inside the point ideal. -/
theorem card_le_height_pointIdeal [Fintype σ] (p : σ → K) :
    (Fintype.card σ : ℕ∞) ≤ (pointIdeal p).height := by
  rw [← Finset.card_univ]
  refine (card_le_height_freezeAt p Finset.univ).trans (Ideal.height_mono ?_)
  have hcomp : (aeval (R := K) p).comp (freezeAt p Finset.univ) = aeval p := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [freezeAt]
  intro f hf
  rw [RingHom.mem_ker] at hf
  rw [mem_pointIdeal, ← aeval_eq_eval, ← hcomp, AlgHom.comp_apply, hf, map_zero]

theorem span_range_le_pointIdeal_iff {p : σ → K} {f : ι → MvPolynomial σ K} :
    Ideal.span (Set.range f) ≤ pointIdeal p ↔ ∀ i, eval p (f i) = 0 := by
  rw [Ideal.span_le]
  constructor
  · exact fun h i => mem_pointIdeal.mp (h (Set.mem_range_self i))
  · rintro h _ ⟨i, rfl⟩
    exact mem_pointIdeal.mpr (h i)

/-- If an isolated point of the original system still solves a stronger system,
then the latter has at least as many equations as coordinates. -/
theorem card_le_of_isolated [Fintype σ] [Fintype τ]
    {p : σ → K} {f : ι → MvPolynomial σ K} {g : τ → MvPolynomial σ K}
    (hiso : pointIdeal p ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (hg : ∀ j, eval p (g j) = 0)
    (hle : Ideal.span (Set.range f) ≤ Ideal.span (Set.range g)) :
    Fintype.card σ ≤ Fintype.card τ := by
  have hmin : pointIdeal p ∈ (Ideal.span (Set.range g)).minimalPrimes := by
    refine ⟨⟨hiso.1.1, span_range_le_pointIdeal_iff.mpr hg⟩, ?_⟩
    intro Q hQ hQp
    exact hiso.2 ⟨hQ.1, hle.trans hQ.2⟩ hQp
  have hfin : pointIdeal p ∈
      (Ideal.span (↑(Finset.univ.image g) : Set (MvPolynomial σ K))).minimalPrimes := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hmin
  have hheight := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hfin
  have hcard := ENat.natCast_le_natCast.mp ((card_le_height_pointIdeal p).trans hheight)
  exact hcard.trans (Finset.card_image_le.trans_eq Finset.card_univ)

/-- A principal open neighbourhood on which `p` is the only common zero certifies
isolation. By the Nullstellensatz, the separator times any function vanishing at
`p` belongs to every prime between the equations and the point ideal. -/
theorem pointIdeal_mem_minimalPrimes_of_separator [Finite σ] [IsAlgClosed K]
    {p : σ → K} {f : ι → MvPolynomial σ K} {g : MvPolynomial σ K}
    (hp : ∀ i, eval p (f i) = 0) (hg : eval p g ≠ 0)
    (hsep : ∀ x : σ → K, (∀ i, eval x (f i) = 0) → eval x g ≠ 0 → x = p) :
    pointIdeal p ∈ (Ideal.span (Set.range f)).minimalPrimes := by
  refine ⟨⟨inferInstance, span_range_le_pointIdeal_iff.mpr hp⟩, ?_⟩
  intro Q hQ hQp u hu
  have hgQ : g ∉ Q := fun h => hg (mem_pointIdeal.mp (hQp h))
  have hgu : g * u ∈ Q := by
    have : Q.IsPrime := hQ.1
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) Q]
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    rw [aeval_eq_eval, map_mul]
    by_cases h : eval x g = 0
    · rw [h, zero_mul]
    have hx' : ∀ i, eval x (f i) = 0 := by
      intro i
      rw [← aeval_eq_eval]
      exact mem_zeroLocus_iff.mp hx _ (hQ.2 (Ideal.subset_span (Set.mem_range_self i)))
    rw [hsep x hx' h, mem_pointIdeal.mp hu, mul_zero]
  exact (hQ.1.mem_or_mem hgu).resolve_left hgQ

end Thresholds
end
