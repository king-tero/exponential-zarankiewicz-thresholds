import Thresholds.OffMatrix
import Thresholds.OffDefs

/-! A sixteenth trace moment bound forces a vertex of large induced degree. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Off

variable {X : Type*}

theorem deviation_symm [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj] (q : ℕ) :
    (deviation G q).IsSymm := by
  apply Matrix.IsSymm.ext
  intro x y
  simp only [deviation, Matrix.of_apply, eq_comm (a := y) (b := x), G.adj_comm y x]

private theorem deviation_row [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj] (q : ℕ)
    {U : Finset X} {x : X} (hx : x ∈ U) :
    ∑ y ∈ U, deviation G q x y =
      (((U : Set X) ∩ G.neighborSet x).ncard : ℝ) - ((U.card : ℝ) - 1) / q := by
  have hentry (y : X) : deviation G q x y =
      (if G.Adj x y then (1 : ℝ) else 0) - 1 / q + (if x = y then (1 : ℝ) / q else 0) := by
    by_cases h : x = y
    · subst y
      simp [deviation]
    · simp [deviation, h]
  have hset : (U : Set X) ∩ G.neighborSet x = ↑(U.filter (G.Adj x)) := by
    ext y
    simp
  simp_rw [hentry]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
    nsmul_eq_mul, Finset.sum_ite_eq, ite_eq_left hx, hset, Set.ncard_coe_finset]
  ring

theorem dense_of_trace [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
    {q R : ℕ} (hq : 0 < q) (hR : 2 ≤ R)
    (ht : (4 * (q : ℝ)) ^ 16 * Matrix.trace ((deviation G q) ^ 16) < (R : ℝ) ^ 16) :
    dense G q R := by
  intro U hU
  by_contra! hsmall
  have htwo : (2 : ℝ) ≤ U.card := by exact_mod_cast hR.trans hU
  have hu : 0 < (U.card : ℝ) := lt_of_lt_of_le (by norm_num) htwo
  let S := ∑ x ∈ U, ∑ y ∈ U, deviation G q x y
  have hsum : (U.card : ℝ) * U.card ≤ -(4 * (q : ℝ)) * S := by
    calc
      _ = ∑ _x ∈ U, (U.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        unfold S
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx => ?_
        have hdeg : 4 * (q : ℝ) * ((U : Set X) ∩ G.neighborSet x).ncard < U.card := by
          exact_mod_cast hsmall x hx
        have hterm : 4 * (q : ℝ) * (((U.card : ℝ) - 1) / q) = 4 * ((U.card : ℝ) - 1) := by
          field_simp
        rw [deviation_row G q hx, neg_mul, mul_sub, hterm]
        linarith only [htwo, hdeg]
  have htU := ht.trans_le (pow_le_pow_left₀ (Nat.cast_nonneg R) (Nat.cast_le.mpr hU) 16)
  have hspec : (-(4 * (q : ℝ)) * S) ^ 16 < ((U.card : ℝ) * U.card) ^ 16 := by
    rw [mul_pow, (show Even 16 by decide).neg_pow, mul_pow (U.card : ℝ)]
    refine (mul_le_mul_of_nonneg_left (trace_test (deviation_symm G q) U) (by positivity)).trans_lt ?_
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left htU (pow_pos hu _)
  exact hspec.not_ge (pow_le_pow_left₀ (by positivity) hsum _)

end Thresholds.Off
