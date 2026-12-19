import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Basic

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo
open MvPolynomial Finset

variable {K D σ : Type*} [Field K] [CommRing D] [Algebra K D] [Fintype σ]

theorem filtered_base (w : σ → ℕ) (J : Ideal (MvPolynomial σ K))
    (φ : MvPolynomial σ K →ₐ[K] D) (A : Subalgebra K D)
    (hz : ∀ i, w i = 0 → φ (X i) ∈ A) (hr : ∀ i, 0 < w i → X i ∈ J.radical) :
    ∃ S : Set D, S.Finite ∧ ∀ (m : σ →₀ ℕ) (c : K),
      (monomial m c ∉ J ∨ Finsupp.weight w m = 0) →
        φ (monomial m c) ∈ Submodule.span A S := by
  classical
  have hpow (i : σ) : ∃ n : ℕ, w i ≠ 0 → X i ^ n ∈ J := by
    by_cases hi : w i = 0
    · exact ⟨0, fun h => False.elim (h hi)⟩
    obtain ⟨n, hn⟩ := hr i (Nat.pos_of_ne_zero hi)
    exact ⟨n, fun _ => hn⟩
  choose N hN using hpow
  let v := fun e : ∀ i, Fin (N i + 1) => ∏ i with w i ≠ 0, φ (X i ^ (e i).val)
  refine ⟨Set.range v, Set.finite_range _, ?_⟩
  intro m c h
  have hexp : monomial m c = C c * ∏ i, X i ^ m i := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hbound (i : σ) (hi : w i ≠ 0) : m i ≤ N i := by
    rcases h with hnot | hzero
    · by_contra! hlt
      apply hnot
      rw [hexp]
      apply J.mem_of_dvd _ (hN i hi)
      exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hlt.le).trans
        (dvd_prod_of_mem (fun j => X j ^ m j) (mem_univ i))) _
    · exact (Finsupp.le_weight w hi m).trans (hzero ▸ Nat.zero_le _)
  have hs : (∏ i with w i ≠ 0, φ (X i ^ m i)) ∈ Submodule.span A (Set.range v) := by
    apply Submodule.subset_span
    refine ⟨fun i => ⟨min (m i) (N i), Nat.lt_succ_of_le (min_le_right _ _)⟩, ?_⟩
    apply Finset.prod_congr rfl
    intro i hi
    change φ (X i ^ min (m i) (N i)) = _
    rw [min_eq_left (hbound i (mem_filter.mp hi).2)]
  have ha : φ (C c) * (∏ i with w i = 0, φ (X i ^ m i)) ∈ A := by
    apply A.mul_mem
    · rw [← MvPolynomial.algebraMap_eq, φ.commutes]
      exact A.algebraMap_mem c
    · apply A.prod_mem
      intro i hi
      rw [map_pow]
      exact A.pow_mem (hz i (mem_filter.mp hi).2) _
  rw [hexp, map_mul, map_prod, ← prod_filter_mul_prod_filter_not univ (fun i => w i = 0),
    ← mul_assoc]
  exact (Submodule.span A (Set.range v)).smul_mem ⟨_, ha⟩ hs

end Thresholds.Geo
end
