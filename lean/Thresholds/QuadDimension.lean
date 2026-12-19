import Thresholds.QuadJump
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Nullstellensatz

/-! Coordinate projections from a chain of primes in the coordinate ring. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Quad
open MvPolynomial

variable {K σ : Type*} [Field K] [Fintype σ] {A : Set (σ → K)} {u : ℕ}

/-- Each strict inclusion contributes one independent coordinate. The initial
prime may lie below the preimage of the first prime of the chain. -/
theorem chain_coords
    {I : Ideal (MvPolynomial σ K)} (s : LTSeries (PrimeSpectrum (MvPolynomial σ K ⧸ I)))
    {p : Ideal (MvPolynomial σ K)} (hp : p.IsPrime)
    (hle : p ≤ s.head.asIdeal.comap (Ideal.Quotient.mk I)) :
    ∃ c : Fin s.length → σ, AlgebraicIndependent K (fun i => Ideal.Quotient.mk p (X (c i))) := by
  induction s using RelSeries.inductionOn generalizing p with
  | singleton x =>
    rw [RelSeries.singleton_length]
    exact ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  | cons s x hx ih =>
    let q := s.head.asIdeal.comap (Ideal.Quotient.mk I)
    have hq : q.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨c, hc⟩ := ih hq le_rfl
    rw [RelSeries.head_cons] at hle
    have hlt : x.asIdeal.comap (Ideal.Quotient.mk I) < q :=
      (Ideal.orderEmbeddingOfSurjective (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective).strictMono (show x.asIdeal < s.head.asIdeal from hx)
    rw [RelSeries.cons_length]
    exact coordinate_jump hp hq (hle.trans_lt hlt) c hc

omit [Fintype σ] in
private theorem coords_as_functions (c : Fin u → σ)
    (hc : AlgebraicIndependent K (fun i => Ideal.Quotient.mk (vanishingIdeal K A) (X (c i)))) :
    AlgebraicIndependent K (fun i (x : A) => x.val (c i)) := by
  apply algebraicIndependent_iff.mpr
  intro f hf
  have hm : rename c f ∈ vanishingIdeal K A := by
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    rw [aeval_rename]
    let ev := Pi.evalAlgHom K (fun _ : A => K) ⟨x, hx⟩
    have he := congrArg ev hf
    rw [comp_aeval_apply, map_zero] at he
    exact he
  apply hc.eq_zero_of_aeval_eq_zero f
  have he := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  let φ := Ideal.Quotient.mkₐ K (vanishingIdeal K A)
  change φ (rename c f) = 0 at he
  rw [← aeval_X_left_apply (rename c f), aeval_rename, comp_aeval_apply] at he
  exact he

/-- A prime component of dimension at least u has u algebraically independent
coordinate functions on its points. -/
theorem component_coords (hp : (vanishingIdeal K A).IsPrime)
    (hd : (u : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K A)) :
    ∃ c : Fin u → σ, AlgebraicIndependent K (fun i (x : A) => x.val (c i)) := by
  unfold ringKrullDim at hd
  obtain ⟨s, rfl⟩ := Order.le_krullDim_iff.mp hd
  obtain ⟨c, hc⟩ := chain_coords s hp (Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap _))
  exact ⟨c, coords_as_functions c hc⟩

end Thresholds.Quad
