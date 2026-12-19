import Thresholds.Systems
import Thresholds.LeadEval

/-! Containment probabilities for the main and terminal equations. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo
open MvPolynomial Thresholds.Clean

/-- If a subspace contains 1 and the designated variables, its `d`th power
contains every polynomial of degree at most `d` in those variables. -/
private theorem rename_mem_pow {K σ τ : Type*} [Field K] {d : ℕ}
    {A : Submodule K (MvPolynomial σ K)} {c : τ → σ}
    (h1 : 1 ∈ A) (hX : ∀ i, X (c i) ∈ A)
    {f : MvPolynomial τ K} (hf : f.totalDegree ≤ d) : rename c f ∈ A ^ d := by
  have hmono (m : τ →₀ ℕ) (r : K) : rename c (monomial m r) ∈ A ^ m.degree := by
    induction m using Finsupp.induction with
    | zero =>
      rw [map_zero, pow_zero, monomial_zero', rename_C]
      exact Submodule.mem_one.mpr ⟨r, rfl⟩
    | single_add i k m _ _ ih =>
      rw [map_add, Finsupp.degree_single, monomial_single_add, map_mul, map_pow, rename_X,
        pow_add]
      exact Submodule.mul_mem_mul (A.pow_mem_pow (hX i) k) ih
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ (fun m hm => ?_)
  have hm' : m.degree ≤ d := (le_totalDegree hm).trans hf
  exact pow_le_pow_right' (Submodule.one_le.mpr h1) hm' (hmono m _)

private theorem bound_of_terminalDegree {K L σ τ : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] {p : Ideal (MvPolynomial σ L)} {e : τ → σ}
    {U : Submodule K (MvPolynomial σ K)} [FiniteDimensional K U] {u T : ℕ}
    (hu : 0 < u) (hp : indepOn p e u)
    (hU : ∀ (c : Fin u → τ) (f : MvPolynomial (Fin u) K),
      f.totalDegree ≤ terminalDegree T u → rename (e ∘ c) f ∈ U) :
    Clean.prob {f : U | MvPolynomial.map (algebraMap K L) f.val ∈ p} ≤
      (Fintype.card K : ℝ) ^ (-(T : ℝ)) := by
  apply (contains_bound hp hU).trans
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (Fintype.one_lt_card (α := K)).le)
    (neg_le_neg (Nat.cast_le.mpr (terminalDegree_spec T hu).2))

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]

theorem main_bound {B R w T v : ℕ} (hv : 24 * T ≤ v ^ 4)
    {p : Ideal (Poly L (R+w) B)} (hp : indepOn p (terminal R w B) (v+1)) :
    Clean.prob {f : MainEq K B R w | mainPoly L 0 f ∈ p} ≤
      (Fintype.card K : ℝ) ^ (-(T : ℝ)) := by
  refine bound_of_terminalDegree (U := polyH K B (Fin.natAdd R : Fin w → Fin (R+w)))
    (Nat.succ_pos v) hp ?_
  intro c f hf
  rw [terminalDegree_eq_four (Nat.succ_pos v) (hv.trans (Nat.pow_le_pow_left v.le_succ 4))] at hf
  refine Submodule.mem_sup_right (rename_mem_pow ?_ ?_ hf)
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · exact fun i => Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self (c i)))

theorem term_bound (B R w T : ℕ) {i : ℕ} (hi : i < w)
    {p : Ideal (Poly L (R+w) B)} (h : w-i ≤ dim p) (hp : p.IsPrime) :
    Clean.prob {f : TermEq K B R w T i | termPoly (T := T) L i f ∈ p} ≤
      (Fintype.card K : ℝ) ^ (-(T : ℝ)) := by
  have ha : indepOn p id (dim p) := coords hp
  refine bound_of_terminalDegree (U := polyT K (R+w) B (terminalDegree T (w-i)))
    (Nat.sub_pos_of_lt hi) (indepOn_shrink h ha) ?_
  intro c f hf
  exact (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_rename_le _ f).trans hf)

end Thresholds.Geo
