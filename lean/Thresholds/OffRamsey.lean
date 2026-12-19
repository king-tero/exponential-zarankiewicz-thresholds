import Thresholds.OffColouring
import Thresholds.OffLower
import Thresholds.HardBound

/-! Ramsey numbers for a clique against several copies of a complete bipartite graph. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Off

open Filter Real

variable {k s t n M : ℕ}

/-- The first order at which every colouring has a forbidden monochromatic subgraph. -/
def number (k s t n : ℕ) : ℕ := sInf {M : ℕ | ¬ avoiding k n s t M}

private theorem finite_threshold (hs : 2 ≤ s) (k t n : ℕ) :
    {M : ℕ | ¬ avoiding k n s t M}.Nonempty := by
  obtain ⟨B,_,h⟩ := Hard.upper hs k t
  obtain ⟨m,hm,hb⟩ := (h.and (eventually_ge_atTop n)).exists
  obtain ⟨N,hN⟩ := exists_nat_gt (B * ((m:ℝ) / Real.log m)^s)
  exact ⟨N,fun hw => hN.not_ge (hm N (witness_extend hb (witness_iff.mpr hw)))⟩

theorem below_number (hs : 2 ≤ s) :
    M < number k s t n ↔ avoiding k n s t M := by
  constructor
  · exact fun h => by_contra fun hn => h.not_ge (Nat.sInf_le (s := {M | ¬ avoiding k n s t M}) hn)
  · intro h
    by_contra! hle
    have hno : ¬ avoiding k n s t (number k s t n) := Nat.sInf_mem (finite_threshold hs k t n)
    exact hno (witness_iff.mp (restrict (witness_iff.mpr h) hle))

/-- Corollary 4(3), including the lower bound for s from two to seven. -/
theorem ramsey_order (hs : 2 ≤ s) (hk : 3 ≤ k) (ht : ordinaryWidth s < t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * ((n:ℝ) / Real.log n)^s ≤ number k s t n ∧
        (number k s t n:ℝ) ≤ C * ((n:ℝ) / Real.log n)^s := by
  obtain ⟨c,hc,h⟩ := lower hs hk ht
  obtain ⟨B,hB,h'⟩ := Hard.upper hs k t
  refine ⟨c,B+1,hc,by linarith,?_⟩
  filter_upwards [h,h',eventually_ge_atTop 2] with n hn hn' hn₂
  obtain ⟨N,hN,hw⟩ := hn
  have hlt := (below_number hs).mpr (witness_iff.mp hw)
  refine ⟨hN.trans (by exact_mod_cast hlt.le), ?_⟩
  have h₁ : (1:ℝ) < n := by exact_mod_cast hn₂
  have hlog := Real.log_pos h₁
  have hratio : 1 ≤ ((n:ℝ) / Real.log n)^s :=
    one_le_pow₀ ((le_div_iff₀ hlog).mpr (by linarith [log_le_sub_one_of_pos (zero_lt_one.trans h₁)]))
  have hpred : number k s t n - 1 < number k s t n := by omega
  have hu := hn' _ (witness_iff.mpr ((below_number hs).mp hpred))
  rw [Nat.cast_sub (by omega : 1 ≤ number k s t n), Nat.cast_one] at hu
  rw [add_mul, one_mul]
  linarith

end Thresholds.Off

