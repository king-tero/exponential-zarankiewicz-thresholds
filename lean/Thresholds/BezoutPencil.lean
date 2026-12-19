import Thresholds.BezoutDefs
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Replacing one equation by a bounded-degree member of its pencil. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Bezout
open MvPolynomial
variable {K σ ι : Type*} [Field K]

/-- Two distinct bad scalars would put both polynomials in the ideal. -/
private theorem bad_scalars {p : Ideal (MvPolynomial σ K)} {g h : MvPolynomial σ K}
    (hm : g ∉ p ∨ h ∉ p) :
    {t : K | g + C t * h ∈ p}.Subsingleton := by
  intro t ht u hu
  by_contra hne
  have hh : h ∈ p := by
    have hs := p.sub_mem ht hu
    rw [add_sub_add_left_eq_sub, ← sub_mul, ← map_sub] at hs
    have he := p.mul_mem_left (C (t - u)⁻¹) hs
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one, one_mul] at he
  have hg : g ∈ p := by
    simpa only [add_sub_cancel_right] using p.sub_mem ht (p.mul_mem_left (C t) hh)
  exact hm.elim (· hg) (· hh)

private theorem sup_span_add {A : Ideal (MvPolynomial σ K)} (g : MvPolynomial σ K)
    {z : MvPolynomial σ K} (hz : z ∈ A) :
    A ⊔ Ideal.span {g + z} = A ⊔ Ideal.span {g} := by
  apply le_antisymm <;> apply sup_le le_sup_left <;> rw [Ideal.span_singleton_le_iff_mem]
  · exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g))
      (Ideal.mem_sup_left hz)
  · simpa only [add_sub_cancel_right] using
      (A ⊔ Ideal.span {g + z}).sub_mem
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self (g + z))) (Ideal.mem_sup_left hz)

/-- Keep the remaining equations fixed while moving the extra generator off a
finite family of ideals, each containing I but missing the final ideal. -/
private theorem adjust [Infinite K] {I : Ideal (MvPolynomial σ K)}
    {f : ι → MvPolynomial σ K} {F : Finset ι} {d : ℕ}
    {P : Set (Ideal (MvPolynomial σ K))} (hfin : P.Finite)
    {T : Ideal (MvPolynomial σ K)} (hP : ∀ p ∈ P, I ≤ p ∧ ¬ T ≤ p)
    (hd : ∀ j ∈ F, (f j).totalDegree ≤ d)
    {a : MvPolynomial σ K} (ha : a.totalDegree ≤ d) (hea : target I f F ⊔ Ideal.span {a} = T) :
    ∃ g : MvPolynomial σ K, g.totalDegree ≤ d ∧ (∀ p ∈ P, g ∉ p) ∧
      target I f F ⊔ Ideal.span {g} = T := by
  induction P, hfin using Set.Finite.induction_on with
  | empty => exact ⟨a, ha, by simp, hea⟩
  | @insert p P _ hfin ih =>
    obtain ⟨g, hg, hm, he⟩ := ih (fun q hq => hP q (Set.mem_insert_of_mem _ hq))
    by_cases hgp : g ∈ p
    · obtain ⟨hIp, hTp⟩ := hP p (Set.mem_insert _ _)
      have hmiss : ¬ f '' (F : Set ι) ⊆ p := by
        intro h
        apply hTp
        rw [← he]
        exact sup_le (sup_le hIp (Ideal.span_le.mpr h)) (p.span_singleton_le_iff_mem.mpr hgp)
      obtain ⟨_, ⟨j, hj, rfl⟩, hjp⟩ := Set.not_subset.mp hmiss
      let bad (q : Ideal (MvPolynomial σ K)) := {t : K | g + C t * f j ∈ q}
      have hb : (⋃ q ∈ insert p P, bad q).Finite := by
        apply (hfin.insert p).biUnion
        intro q hq
        apply Set.Subsingleton.finite
        apply bad_scalars
        rcases Set.mem_insert_iff.mp hq with rfl | h
        · exact Or.inr hjp
        · exact Or.inl (hm q h)
      obtain ⟨t, ht⟩ := hb.exists_notMem
      refine ⟨g + C t * f j, (totalDegree_add _ _).trans (max_le hg ?_), ?_, ?_⟩
      · rw [C_mul']
        exact (totalDegree_smul_le _ _).trans (hd j hj)
      · exact fun q hq h => ht (Set.mem_iUnion₂.mpr ⟨q, hq, h⟩)
      · have hj' : f j ∈ target I f F :=
          Ideal.mem_sup_right (Ideal.subset_span (Set.mem_image_of_mem f hj))
        exact (sup_span_add g ((target I f F).mul_mem_left (C t) hj')).trans he
    · refine ⟨g, hg, ?_, he⟩
      intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | h
      · exact hgp
      · exact hm q h

/-- Replace the equation at i by a polynomial of degree at most d avoiding
all relevant minimal primes. The remaining equations give the same target ideal. -/
theorem pencil [Infinite K] [Fintype σ] [DecidableEq ι]
    {I : Ideal (MvPolynomial σ K)} {S : Finset (Ideal (MvPolynomial σ K))}
    {f : ι → MvPolynomial σ K} {F : Finset ι} {i : ι} {d : ℕ}
    (hS : (S : Set _) ⊆ (target I f F).minimalPrimes)
    (hno : ∀ s ∈ S, s ∉ I.minimalPrimes)
    (hi : i ∈ F) (hd : ∀ j ∈ F, (f j).totalDegree ≤ d) :
    ∃ g : MvPolynomial σ K, g.totalDegree ≤ d ∧ (∀ p ∈ relevant I S, g ∉ p) ∧
      target (I ⊔ Ideal.span {g}) f (F.erase i) = target I f F := by
  have hfin : (relevant I S).Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).subset (fun _ hp => hp.1)
  have hP (p) (hp : p ∈ relevant I S) : I ≤ p ∧ ¬ target I f F ≤ p := by
    obtain ⟨hp, s, hs, hps⟩ := hp
    refine ⟨hp.1.2, fun h => hno s hs ?_⟩
    have hsp : s ≤ p := (hS hs).2 ⟨hp.1.1, h⟩ hps
    exact (le_antisymm hps hsp) ▸ hp
  have hbase : target I f (F.erase i) ⊔ Ideal.span {f i} = target I f F := by
    conv_rhs => rw [← Finset.insert_erase hi]
    unfold target
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, sup_right_comm, sup_assoc]
  obtain ⟨g, hg, hm, he⟩ := adjust hfin hP
    (fun j hj => hd j (Finset.erase_subset i F hj)) (hd i hi) hbase
  refine ⟨g, hg, hm, ?_⟩
  unfold target at he ⊢
  rw [sup_right_comm]
  exact he

end Thresholds.Bezout
