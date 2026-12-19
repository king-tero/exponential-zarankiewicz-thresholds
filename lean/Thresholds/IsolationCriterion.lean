import Thresholds.LocalBarrier
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

set_option autoImplicit false
set_option warningAsError true

open MvPolynomial
noncomputable section
namespace Thresholds

variable {K σ ι : Type*} [Field K] [Finite σ]

/-- The converse implication, using a separator for each other minimal prime. -/
theorem separator_of_isolated {p : σ → K} {f : ι → MvPolynomial σ K}
    (h : pointIdeal p ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    ∃ g : MvPolynomial σ K, eval p g ≠ 0 ∧ ∀ x : σ → K,
      (∀ i, eval x (f i) = 0) → eval x g ≠ 0 → x = p := by
  classical
  let I := Ideal.span (Set.range f)
  let S := I.minimalPrimes \ {pointIdeal p}
  have hs : S.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).sdiff
  let _ := hs.fintype
  have hex (Q : S) : ∃ g, g ∈ Q.val ∧ eval p g ≠ 0 := by
    by_contra! hn
    have hp : Q.val ≤ pointIdeal p := fun g hg => mem_pointIdeal.mpr (hn g hg)
    have he : Q.val = pointIdeal p := le_antisymm hp (h.2 Q.property.1.1 hp)
    exact Q.property.2 (Set.mem_singleton_iff.mpr he)
  choose g hg hp using hex
  refine ⟨∏ Q, g Q, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun Q _ => hp Q)
  intro x hx hxg
  have hi : I ≤ pointIdeal x := span_range_le_pointIdeal_iff.mpr hx
  obtain ⟨Q, hQ, hQx⟩ := Ideal.exists_minimalPrimes_le hi
  by_cases he : Q = pointIdeal p
  · subst Q
    funext i
    have hm : X i - C (p i) ∈ pointIdeal p := by simp
    have hxi := mem_pointIdeal.mp (hQx hm)
    simpa [sub_eq_zero] using hxi
  · let q : S := ⟨Q, hQ, he⟩
    rw [map_prod] at hxg
    exact (Finset.prod_ne_zero_iff.mp hxg q (Finset.mem_univ q) (mem_pointIdeal.mp (hQx (hg q)))).elim

/-- Under the theorem's vanishing hypotheses, the exact geometric predicate is equivalent
to the point ideal being minimal over the scalar-extended system. -/
theorem geometric_iff_minimal {p : σ → K} {f : ι → MvPolynomial σ K}
    (hp : ∀ i, eval p (f i) = 0) :
    isolatesGeometrically p f ↔
      pointIdeal (algebraMap K (AlgebraicClosure K) ∘ p) ∈
        (Ideal.span (Set.range (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) ∘ f))).minimalPrimes := by
  let φ := algebraMap K (AlgebraicClosure K)
  have he : ∀ i, eval (φ ∘ p) (MvPolynomial.map φ (f i)) = 0 := by
    intro i
    rw [eval_map, ← eval₂_comp, hp, map_zero]
  constructor
  · rintro ⟨g, hg, hsep⟩
    exact pointIdeal_mem_minimalPrimes_of_separator
      (f := MvPolynomial.map φ ∘ f) he hg hsep
  · exact fun h => separator_of_isolated h

end Thresholds
end
