import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Lifting algebraically independent coordinates across a strict inclusion of prime ideals. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Quad

open MvPolynomial

variable {K σ : Type*} [Field K]

/-- An element killed by the quotient map cannot be algebraic over a set
of coordinates whose images remain algebraically independent. -/
private theorem transcendental_of_killed {A B ι : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [Algebra K A] [Algebra K B] (π : A →ₐ[K] B) (x : ι → A)
    (h : AlgebraicIndependent K (π ∘ x)) {y : A} (hy : y ≠ 0) (hπ : π y = 0) :
    Transcendental (Algebra.adjoin K (Set.range x)) y := by
  intro halg
  obtain ⟨r, hr, t, ht⟩ := halg.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hy)
  have hz : π (r : A) = 0 := by
    change π (algebraMap (Algebra.adjoin K (Set.range x)) A r) = 0
    rw [ht, map_mul, hπ, zero_mul]
  have hx := AlgebraicIndependent.of_comp π h
  have hz' : hx.repr r = 0 := by
    apply (algebraicIndependent_iff_injective_aeval.mp h)
    rw [map_zero]
    change aeval (fun i ↦ π (x i)) (hx.repr r) = 0
    rw [← comp_aeval, AlgHom.comp_apply, hx.aeval_repr, hz]
  apply hr
  apply Subtype.ext
  rw [← hx.aeval_repr r, hz', map_zero]
  rfl

private theorem algebraic_of_coordinates {p : Ideal (MvPolynomial σ K)} [p.IsPrime]
    (R : Subalgebra K (MvPolynomial σ K ⧸ p))
    (hall : ∀ i, IsAlgebraic R (Ideal.Quotient.mk p (X i))) (f : MvPolynomial σ K) :
    IsAlgebraic R (Ideal.Quotient.mk p f) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact isAlgebraic_algebraMap (⟨_, R.algebraMap_mem c⟩ : R)
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | mul_X f i hf => rw [map_mul]; exact hf.mul (hall i)

/-- At every strict prime inclusion one more coordinate can be added to
the independent coordinates inherited from the larger ideal. -/
theorem coordinate_jump [Fintype σ] {p q : Ideal (MvPolynomial σ K)}
    (hp : p.IsPrime) (_hq : q.IsPrime) (hlt : p < q) {u : ℕ} (c : Fin u → σ)
    (h : AlgebraicIndependent K (fun i ↦ Ideal.Quotient.mk q (X (c i)))) :
    ∃ d : Fin (u + 1) → σ, AlgebraicIndependent K (fun i ↦ Ideal.Quotient.mk p (X (d i))) := by
  let x (i : Fin u) := Ideal.Quotient.mk p (X (c i))
  let π := Ideal.Quotient.factorₐ K hlt.le
  have hind : AlgebraicIndependent K (π ∘ x) := h
  have hx := AlgebraicIndependent.of_comp π hind
  obtain ⟨f, hfq, hfp⟩ := SetLike.exists_of_lt hlt
  have hf := transcendental_of_killed π x hind
    (y := Ideal.Quotient.mk p f) (mt Ideal.Quotient.eq_zero_iff_mem.mp hfp)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hfq)
  have hex : ∃ i, Transcendental (Algebra.adjoin K (Set.range x)) (Ideal.Quotient.mk p (X i)) := by
    by_contra! hall
    apply hf
    exact algebraic_of_coordinates _ (fun i ↦ not_not.mp (hall i)) f
  obtain ⟨i, hi⟩ := hex
  let d (o : Option (Fin u)) := o.elim i c
  have hd : AlgebraicIndependent K (fun o ↦ Ideal.Quotient.mk p (X (d o))) := by
    have he : (fun o ↦ Ideal.Quotient.mk p (X (d o))) =
        (fun o : Option (Fin u) ↦ o.elim (Ideal.Quotient.mk p (X i)) x) := by
      funext o
      cases o <;> rfl
    rw [he]
    exact (hx.option_iff_transcendental _).mpr hi
  exact ⟨d ∘ _root_.finSuccEquiv u, hd.comp _ (_root_.finSuccEquiv u).injective⟩

end Thresholds.Quad
