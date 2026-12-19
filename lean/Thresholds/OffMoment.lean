import Thresholds.OffExpectation
import Thresholds.OffWalk
import Thresholds.OffTrace

/-! Bounding the expected trace by grouping walks by their support size. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Off

open Finset

private theorem support_cost {x q : ℝ} (hq : 0 < q) (h : q ≤ x) {j : ℕ} (hj : j ≤ 8) :
    16^16 * x^(j+1) / q^j ≤ 16^16 * x^9 / q^8 := by
  have hx := hq.trans_le h
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show 8 = (8-j) + j by omega, pow_add q]
  calc
    _ ≤ 16^16 * x^(j+1) * (x^(8-j) * q^j) := by gcongr
    _ = _ := by
      rw [← mul_assoc, mul_assoc (16^16 : ℝ), ← pow_add, show j+1+(8-j) = 9 by omega]

theorem moment_bound {Ω X K : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]
    [Fintype K] [Field K] [DecidableEq K] {χ : Ω → Finset X → K}
    (hu : uniformPairs χ) (h : Fintype.card K ≤ Fintype.card X) :
    average (fun ω => Matrix.trace ((centre (χ ω))^16)) ≤
      9*16^16 * (Fintype.card X : ℝ)^9 / (Fintype.card K : ℝ)^8 := by
  let F (f : Fin 16 → X) := average (fun ω => weight (centre (χ ω)) f)
  have hw : average (fun ω => Matrix.trace ((centre (χ ω))^16)) = ∑ f, F f := by
    simp only [F, average, ← walk_trace, walkSum]
    rw [sum_comm, sum_div]
  have hs : ∑ f, F f = ∑ j ∈ range 9, ∑ f with (support f).card = j, F f := by
    rw [sum_fiberwise_eq_sum_filter univ (range 9) (fun f => (support f).card)]
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro f hf hnot
    exact single_zero hu (fun hp => hnot (mem_filter.mpr
      ⟨hf, mem_range.mpr (Nat.lt_succ_of_le (paired_card hp))⟩))
  rw [hw, hs]
  refine (sum_le_card_nsmul _ _ (16^16 * (Fintype.card X : ℝ)^9 / (Fintype.card K : ℝ)^8)
    ?_).trans_eq ?_
  · intro j hj
    have hj' : j ≤ 8 := Nat.le_of_lt_succ (mem_range.mp hj)
    refine le_trans ?_ (support_cost (by positivity) (Nat.cast_le.mpr h) hj')
    refine (sum_le_card_nsmul _ _ (1 / (Fintype.card K : ℝ)^j) ?_).trans ?_
    · intro f hf
      exact (weight_average hu f).trans_eq (by rw [(mem_filter.mp hf).2])
    rw [nsmul_eq_mul, mul_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hc : (univ.filter fun f : Fin 16 → X => (support f).card = j).card =
        {f : Fin 16 → X | (support f).card = j}.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext f
      simp
    rw [hc]
    exact_mod_cast walk_count X j
  · rw [card_range, nsmul_eq_mul]
    push_cast
    ring

end Thresholds.Off
