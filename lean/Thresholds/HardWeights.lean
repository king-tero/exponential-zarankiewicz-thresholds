import Thresholds.HardDefs

/-! Elementary bounds for the independent-set partition function and its loads. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Hard

variable {X : Type*} (G : SimpleGraph X) (U : Finset X) {a : ℝ}

/-- The empty set has weight one. Summing over all subsets gives an upper bound. -/
theorem Z_bounds (ha : 0 < a) :
    1 ≤ Z G U a ∧ Z G U a ≤ Real.exp (a * (U.card : ℝ)) := by
  classical
  unfold Z
  constructor
  · have he : ∅ ∈ family G U := (mem_family G).mpr ⟨Finset.empty_subset _, by simp [stable]⟩
    simpa using Finset.single_le_sum (f := fun I : Finset X => a^I.card)
      (fun _ _ => by positivity) he
  calc
    _ ≤ ∑ I ∈ U.powerset, a^I.card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (a+1)^U.card := by simpa using Finset.sum_pow_mul_eq_add_pow a 1 U
    _ ≤ (Real.exp a)^U.card := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp a) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_comm]

variable [DecidableEq X]

/-- Each stable set contributes once at each of its vertices. -/
theorem total_eq (a : ℝ) :
    total G U a = ∑ I ∈ family G U, (I.card : ℝ) * a^I.card := by
  rw [total]
  simp only [load]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr ((mem_family G).mp hI).1, Finset.sum_const, nsmul_eq_mul]

theorem load_nonneg (ha : 0 < a) (x : X) : 0 ≤ load G U a x := by
  refine Finset.sum_nonneg fun I _ => ?_
  split <;> positivity

end Thresholds.Hard
