import Thresholds.CoordDim
import Thresholds.BezoutZeros
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! Cutting a weighted affine cone down to its vertex. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo
open MvPolynomial

variable {K σ : Type*} [Field K]

/-- Weighted scaling multiplies the value by the corresponding power of t. -/
theorem eval_weighted {w : σ → ℕ} {d : ℕ} {f : MvPolynomial σ K}
    (hf : f.IsWeightedHomogeneous w d)
    (x : σ → K) (t : K) :
    eval (fun j => t ^ w j * x j) f = t ^ d * eval x f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have he : ∑ j ∈ m.support, w j * m j = d := by
    simpa only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm]
      using hf (mem_support_iff.mp hm)
  simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, he]
  exact mul_left_comm _ _ _

theorem mem_zeroLocus_sup_range {ι : Type*}
    {I : Ideal (MvPolynomial σ K)} {f : ι → MvPolynomial σ K} {x : σ → K} :
    x ∈ zeroLocus K (I ⊔ Ideal.span (Set.range f)) ↔
      x ∈ zeroLocus K I ∧ ∀ i, eval x (f i) = 0 := by
  have h (J : Ideal (MvPolynomial σ K)) : x ∈ zeroLocus K J ↔ J ≤ pointIdeal x := by
    simp only [mem_zeroLocus_iff, aeval_eq_eval]
    exact ⟨fun h _ hp => mem_pointIdeal.mpr (h _ hp), fun h _ hp => mem_pointIdeal.mp (h hp)⟩
  rw [h, h, sup_le_iff, span_range_le_pointIdeal_iff]

variable [IsAlgClosed K] [Fintype σ] {I : Ideal (MvPolynomial σ K)} {n : ℕ}
    {w : σ → ℕ} {d : ℕ}

/-- A positive-dimensional prime misses some coordinate, hence also a power
of that coordinate of weighted degree d. Avoid all these primes simultaneously. -/
private theorem slice_avoid (I : Ideal (MvPolynomial σ K)) (hw : ∀ i, w i ∣ d) :
    ∃ g : MvPolynomial σ K, g.IsWeightedHomogeneous w d ∧
      ∀ p ∈ I.minimalPrimes, 0 < dim p → g ∉ p := by
  let P := {p | p ∈ I.minimalPrimes ∧ 0 < dim p}
  have hfin : P.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).subset fun _ hp => hp.1
  have : Finite P := hfin.to_subtype
  let W := weightedHomogeneousSubmodule K w d
  let U (p : P) : Submodule K W := (p.val.restrictScalars K).comap W.subtype
  have hU (p : P) : U p ≠ ⊤ := by
    obtain ⟨c, hc⟩ := coords p.property.1.1.1
    let k : Fin (dim p.val) := ⟨0, p.property.2⟩
    let j := c k
    have hpow : (X j : MvPolynomial σ K) ^ (d / w j) ∈ W := by
      have h := (isWeightedHomogeneous_X K w j).pow (d / w j)
      rw [smul_eq_mul, Nat.div_mul_cancel (hw j)] at h
      exact h
    intro he
    have hm : (⟨_, hpow⟩ : W) ∈ U p := by rw [he]; exact Submodule.mem_top
    exact hc.ne_zero k (Ideal.Quotient.eq_zero_iff_mem.mpr
      (p.property.1.1.1.mem_of_pow_mem (d / w j) hm))
  obtain ⟨g, hg⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U hU
  exact ⟨g.val, g.property, fun p hp h => hg ⟨p, hp, h⟩⟩

/-- Without any cone assumption, n weighted slices suffice for a finite zero set. -/
theorem finite_slices (hw : ∀ i, w i ∣ d)
    (hi : ∀ p ∈ I.minimalPrimes, dim p ≤ n) :
    ∃ f : Fin n → MvPolynomial σ K, (∀ i, (f i).IsWeightedHomogeneous w d) ∧
      (zeroLocus K (I ⊔ Ideal.span (Set.range f))).Finite := by
  induction n generalizing I with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    simp only [Set.range_eq_empty, Ideal.span_empty, sup_bot_eq]
    exact Bezout.finite_of_point_minimal I
      (fun p hp => dim_zero_point hp.1.1 (Nat.eq_zero_of_le_zero (hi p hp)))
  | succ n ih =>
    obtain ⟨g, hg, havoid⟩ := slice_avoid I hw
    have hnext (q) (hq : q ∈ (I ⊔ Ideal.span {g}).minimalPrimes) : dim q ≤ n := by
      have : q.IsPrime := hq.1.1
      obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hq.1.2)
      rcases hpq.eq_or_lt with rfl | hlt
      · by_contra! hpos
        exact havoid p hp ((Nat.zero_le n).trans_lt hpos)
          (hq.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)))
      · exact Nat.le_of_lt_succ ((dim_strict hp.1.1 hq.1.1 hlt).trans_le (hi p hp))
    obtain ⟨f, hf, hfin⟩ := ih hnext
    refine ⟨Fin.cons g f, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hg
      | succ i => exact hf i
    · rw [Fin.range_cons, Ideal.span_insert, ← sup_assoc]
      exact hfin

/-- Cut a cone of dimension at most n by n weighted forms. Divisibility by
each weight and positivity of d already imply positivity of the weights. -/
theorem extra_slices (hw : ∀ i, w i ∣ d) (hd : 0 < d)
    (hi : ∀ p ∈ I.minimalPrimes, dim p ≤ n)
    (hcone : ∀ x ∈ zeroLocus K I, ∀ t : K, (fun j => t ^ w j * x j) ∈ zeroLocus K I) :
    ∃ f : Fin n → MvPolynomial σ K, (∀ i, (f i).IsWeightedHomogeneous w d) ∧
      ∀ j : σ, X j ∈ (I ⊔ Ideal.span (Set.range f)).radical := by
  obtain ⟨f, hf, hfin⟩ := finite_slices hw hi
  refine ⟨f, hf, fun j => ?_⟩
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
  intro x hx
  rw [aeval_X]
  by_contra hne
  obtain ⟨z, hz⟩ := (hfin.image (fun y => y j)).exists_notMem
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (z / x j) (Nat.pos_of_dvd_of_pos (hw j) hd)
  apply hz
  refine ⟨fun k => t ^ w k * x k, ?_, ?_⟩
  · rw [mem_zeroLocus_sup_range] at hx ⊢
    refine ⟨hcone x hx.1 t, fun i => ?_⟩
    rw [eval_weighted (hf i), hx.2 i, mul_zero]
  · exact (eq_div_iff hne).mp ht

end Thresholds.Geo
