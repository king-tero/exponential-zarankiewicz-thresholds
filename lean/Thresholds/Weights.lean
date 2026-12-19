import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted linearization in the polynomial ring, modulo centered low-weight variables. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds
open MvPolynomial Finset
variable {σ K : Type*} [Field K]

/-- The centered coordinates whose weights are at most the threshold. -/
def freezeGen (p : σ → K) (w : σ → ℝ) (t : ℝ) (j : {j // w j ≤ t}) :
    MvPolynomial σ K :=
  X j.val - C (p j.val)

def freezeIdeal (p : σ → K) (w : σ → ℝ) (t : ℝ) : Ideal (MvPolynomial σ K) :=
  Ideal.span (Set.range (freezeGen p w t))

private theorem freeze_prod (p : σ → K) (w : σ → ℝ) (t : ℝ) (m : σ →₀ ℕ)
    (s : Finset σ) (hs : ∀ j ∈ s, w j ≤ t) :
    Ideal.Quotient.mk (freezeIdeal p w t) (∏ j ∈ s, (X j : MvPolynomial σ K) ^ m j) =
      Ideal.Quotient.mk (freezeIdeal p w t) (C (∏ j ∈ s, p j ^ m j)) := by
  simp only [map_prod, map_pow]
  refine prod_congr rfl fun j hj => congrArg (fun x => x ^ m j) ?_
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨⟨j, hs j hj⟩, rfl⟩)

private theorem freeze_monomial (p : σ → K) (w : σ → ℝ) (t : ℝ) (m : σ →₀ ℕ) (a : K)
    (hs : ∀ j ∈ m.support, w j ≤ t) :
    Ideal.Quotient.mk (freezeIdeal p w t) (monomial m a) =
      Ideal.Quotient.mk (freezeIdeal p w t) (C (eval p (monomial m a))) := by
  rw [eval_monomial, monomial_eq]
  simp only [Finsupp.prod, map_mul]
  rw [freeze_prod p w t m m.support hs]

variable [Fintype σ]

/-- Every monomial of the polynomial has weight at most `d`. -/
def weightBound (w : σ → ℝ) (f : MvPolynomial σ K) (d : ℝ) : Prop :=
  ∀ m ∈ f.support, (∑ j, (m j : ℝ) * w j) ≤ d

/-- Linear combinations of the centered coordinates in the next weight band. -/
def weightLinear (p : σ → K) (w : σ → ℝ) (t : ℝ) :
    ({j // t < w j ∧ w j ≤ 2 * t} → K) →ₗ[K] MvPolynomial σ K where
  toFun v := ∑ j, v j • (X j.val - C (p j.val))
  map_add' v u := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' a v := by simp only [Pi.smul_apply, RingHom.id_apply, smul_sum, smul_assoc]

theorem weightLinear_apply (p : σ → K) (w : σ → ℝ) (t : ℝ)
    (v : {j // t < w j ∧ w j ≤ 2 * t} → K) :
    weightLinear p w t v = ∑ j, C (v j) * (X j.val - C (p j.val)) := by
  simp [weightLinear, C_mul']

private theorem weightLinear_single (p : σ → K) (w : σ → ℝ) (t : ℝ)
    (j : {j // t < w j ∧ w j ≤ 2 * t}) (a : K) :
    ∃ v, weightLinear p w t v = C a * (X j.val - C (p j.val)) := by
  classical
  refine ⟨Pi.single j a, ?_⟩
  rw [weightLinear_apply, Fintype.sum_eq_single j]
  · simp
  · intro i hij
    simp [Pi.single_eq_of_ne hij]

variable {p : σ → K} {w : σ → ℝ} {t : ℝ} {f : MvPolynomial σ K}

private theorem weight_term_le {m : σ →₀ ℕ} {j : σ} {d : ℝ}
    (hw : ∀ i, 0 < w i) (hm : (∑ i, (m i : ℝ) * w i) ≤ d) (hj : j ∈ m.support) :
    w j ≤ (m j : ℝ) * w j ∧ (m j : ℝ) * w j ≤ d := by
  have h1 : (1 : ℝ) ≤ m j := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
  exact ⟨le_mul_of_one_le_left (hw j).le h1, le_trans
    (single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw i).le) (mem_univ j)) hm⟩

/-- A polynomial of weight at most `t` vanishing at `p` belongs to the frozen ideal. -/
theorem weightBound_mem_freezeIdeal (hw : ∀ j, 0 < w j) (hf : eval p f = 0)
    (hb : weightBound w f t) : f ∈ freezeIdeal p w t := by
  have hq : Ideal.Quotient.mk (freezeIdeal p w t) f =
      Ideal.Quotient.mk (freezeIdeal p w t) (C (eval p f)) := by
    rw [f.as_sum]
    simp only [map_sum]
    refine sum_congr rfl fun m hm => freeze_monomial p w t m _ fun j hj => ?_
    exact (weight_term_le hw (hb m hm) hj).elim le_trans
  rw [hf, map_zero, map_zero] at hq
  exact Ideal.Quotient.eq_zero_iff_mem.mp hq

private theorem unique_heavy_variable [DecidableEq σ] {m : σ →₀ ℕ} {j : σ}
    (hw : ∀ i, 0 < w i) (ht : 0 < t) (hm : (∑ i, (m i : ℝ) * w i) ≤ 2 * t)
    (hj : j ∈ m.support) (hjt : t < w j) :
    w j ≤ 2 * t ∧ m j = 1 ∧ ∀ k ∈ m.support.erase j, w k ≤ t := by
  obtain ⟨hle, hbound⟩ := weight_term_le hw hm hj
  refine ⟨hle.trans hbound, ?_, ?_⟩
  · by_contra hne
    have h2 : (2 : ℝ) ≤ m j := by
      exact_mod_cast (Nat.two_le_iff _).mpr ⟨Finsupp.mem_support_iff.mp hj, hne⟩
    linarith [mul_le_mul_of_nonneg_right h2 (ht.trans hjt).le]
  · intro k hk
    obtain ⟨hne, hmem⟩ := mem_erase.mp hk
    have hp : (∑ i ∈ ({k, j} : Finset σ), (m i : ℝ) * w i) ≤ 2 * t :=
      le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (hw i).le)) hm
    rw [sum_pair hne] at hp
    linarith [(weight_term_le hw hm hmem).1]

private theorem linearize_monomial (p : σ → K) (hw : ∀ i, 0 < w i) (ht : 0 < t)
    (m : σ →₀ ℕ) (a : K) (hm : (∑ i, (m i : ℝ) * w i) ≤ 2 * t) :
    ∃ v, Ideal.Quotient.mk (freezeIdeal p w t) (monomial m a) =
      Ideal.Quotient.mk (freezeIdeal p w t) (C (eval p (monomial m a))) +
      Ideal.Quotient.mk (freezeIdeal p w t) (weightLinear p w t v) := by
  classical
  by_cases hlow : ∀ j ∈ m.support, w j ≤ t
  · refine ⟨0, ?_⟩
    rw [map_zero, map_zero, add_zero, freeze_monomial p w t m a hlow]
  push Not at hlow
  obtain ⟨j, hj, hjt⟩ := hlow
  obtain ⟨hbound, hone, hrest⟩ := unique_heavy_variable hw ht hm hj hjt
  obtain ⟨v, hv⟩ := weightLinear_single p w t ⟨j, hjt, hbound⟩
    (a * ∏ k ∈ m.support.erase j, p k ^ m k)
  refine ⟨v, ?_⟩
  rw [hv, eval_monomial, monomial_eq]
  simp only [Finsupp.prod]
  rw [← prod_erase_mul m.support (fun k => (X k : MvPolynomial σ K) ^ m k) hj,
    ← prod_erase_mul m.support (fun k => p k ^ m k) hj, hone, pow_one, pow_one]
  simp only [map_mul, map_sub]
  rw [freeze_prod p w t m _ hrest]
  ring

/-- Modulo the frozen ideal, a polynomial of weight at most `2 * t` vanishing at `p`
is a linear combination over `K` of the centered coordinates of weights in `(t, 2 * t]`. -/
theorem weightBound_linearize (hw : ∀ j, 0 < w j) (ht : 0 < t) (hf : eval p f = 0)
    (hb : weightBound w f (2 * t)) :
    ∃ v, f - weightLinear p w t v ∈ freezeIdeal p w t := by
  classical
  choose v hv using fun x : ↥f.support =>
    linearize_monomial p hw ht x.val (f.coeff x.val) (hb x.val x.property)
  let g (x : ↥f.support) := monomial x.val (f.coeff x.val)
  have hg : (∑ x, g x) = f :=
    (sum_coe_sort f.support (fun m => monomial m (f.coeff m))).trans f.as_sum.symm
  have hq : Ideal.Quotient.mk (freezeIdeal p w t) (∑ x, g x) =
      Ideal.Quotient.mk (freezeIdeal p w t) (C (eval p (∑ x, g x))) +
      Ideal.Quotient.mk (freezeIdeal p w t) (weightLinear p w t (∑ x, v x)) := by
    simp only [map_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => hv x
  rw [hg, hf, map_zero, map_zero, zero_add] at hq
  exact ⟨∑ x, v x, Ideal.Quotient.eq.mp hq⟩

end Thresholds

