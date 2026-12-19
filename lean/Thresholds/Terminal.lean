import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.IntervalCases

/-! The terminal degrees in §2. A slightly sharper pointwise estimate lets us
use the central binomial bound in place of Stirling's formula. -/

namespace Thresholds
open Finset

/-- One term of Vandermonde's identity, with the first binomial reflected. -/
theorem terminal_vandermonde {i : ℕ} (hi : 4 ≤ i) (j : ℕ) :
    i.choose 4 * j.choose 4 ≤ (i + j).choose i := by
  have hm : (i - 4, 4) ∈ antidiagonal i := mem_antidiagonal.mpr (Nat.sub_add_cancel hi)
  rw [Nat.add_choose_eq, ← Nat.choose_symm hi]
  exact single_le_sum_of_canonicallyOrdered
    (f := fun p : ℕ × ℕ => i.choose p.1 * j.choose p.2) hm

/-- Compare normalized binomial coefficients by pairing their falling factors. -/
private theorem choose_ratio {k n : ℕ} (h : k ≤ n) (r : ℕ) :
    k.choose r * n ^ r ≤ n.choose r * k ^ r := by
  have hd : k.descFactorial r * n ^ r ≤ n.descFactorial r * k ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hf : (k - r) * n ≤ (n - r) * k := by
        rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm n k]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left r h) _
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      calc
        _ = ((k - r) * n) * (k.descFactorial r * n ^ r) := by ring
        _ ≤ ((n - r) * k) * (n.descFactorial r * k ^ r) := Nat.mul_le_mul hf ih
        _ = _ := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose, mul_assoc, mul_assoc] at hd
  exact Nat.le_of_mul_le_mul_left hd (Nat.factorial_pos _)

private theorem choose_four_lower {n : ℕ} (hn : 4 ≤ n) :
    n ^ 4 ≤ 256 * n.choose 4 := by
  simpa [Nat.choose_self, mul_comm] using choose_ratio hn 4

private theorem choose_four_lower_five {n : ℕ} (hn : 5 ≤ n) :
    n ^ 4 ≤ 125 * n.choose 4 := by
  have h := choose_ratio hn 4
  rw [show Nat.choose 5 4 = 5 by decide, show (5 : ℕ) ^ 4 = 625 by decide,
    mul_comm (n.choose 4)] at h
  omega

/-- The inequality (ij/16)^4 ≤ binom(i,4) binom(j,4), with denominators cleared. -/
theorem terminal_vandermonde_lower {i j : ℕ} (hi : 4 ≤ i) (hj : 4 ≤ j) :
    (i * j) ^ 4 ≤ 16 ^ 4 * (i.choose 4 * j.choose 4) := by
  rw [mul_pow]
  calc
    _ ≤ (256 * i.choose 4) * (256 * j.choose 4) :=
      Nat.mul_le_mul (choose_four_lower hi) (choose_four_lower hj)
    _ = _ := by ring

private theorem terminalIndex_exists (T : ℕ) : ∃ v : ℕ, 24 * T ≤ v ^ 4 :=
  ⟨24 * T, Nat.le_self_pow (by decide) _⟩

/-- The integer ceiling of the fourth root of 24T. -/
def terminalIndex (T : ℕ) : ℕ := Nat.find (terminalIndex_exists T)

theorem terminalIndex_spec (T : ℕ) : 24 * T ≤ terminalIndex T ^ 4 :=
  Nat.find_spec (terminalIndex_exists T)

theorem terminalIndex_le {T v : ℕ} (h : 24 * T ≤ v ^ 4) : terminalIndex T ≤ v :=
  Nat.find_min' _ h

theorem terminalDegree_exists (T : ℕ) {i : ℕ} (hi : 0 < i) :
    ∃ j : ℕ, 4 ≤ j ∧ T ≤ (i + j).choose i := by
  refine ⟨T + 4, by omega, ?_⟩
  rw [Nat.choose_symm_add]
  calc
    T ≤ 1 + (T + 4) := by omega
    _ = (1 + (T + 4)).choose (T + 4) := by rw [← Nat.choose_symm_add, Nat.choose_one_right]
    _ ≤ _ := Nat.choose_le_choose _ (by omega)

/-- Least admissible degree for positive indices. Index zero is unused. -/
def terminalDegree (T i : ℕ) : ℕ :=
  if hi : 0 < i then Nat.find (terminalDegree_exists T hi) else 4

theorem terminalDegree_spec (T : ℕ) {i : ℕ} (hi : 0 < i) :
    4 ≤ terminalDegree T i ∧ T ≤ (i + terminalDegree T i).choose i := by
  rw [terminalDegree, dite_eq_left hi]
  exact Nat.find_spec (terminalDegree_exists T hi)

theorem terminalDegree_le {T i j : ℕ} (hi : 0 < i) (hj : 4 ≤ j)
    (h : T ≤ (i + j).choose i) : terminalDegree T i ≤ j := by
  rw [terminalDegree, dite_eq_left hi]
  exact Nat.find_min' _ ⟨hj, h⟩

theorem terminalDegree_antitone (T : ℕ) {i k : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    terminalDegree T k ≤ terminalDegree T i := by
  obtain ⟨h4, hT⟩ := terminalDegree_spec T hi
  apply terminalDegree_le (hi.trans_le hik) h4
  rw [Nat.choose_symm_add] at hT ⊢
  exact hT.trans (Nat.choose_le_choose _ (Nat.add_le_add_right hik _))

private theorem terminal_choose_lower (i j : ℕ) :
    (j + 1) ^ i ≤ i.factorial * (i + j).choose i := by
  rw [Nat.add_comm i j, ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact Nat.pow_succ_le_ascFactorial _ _

/-- Starting at the fourth-root cutoff, degree four suffices. -/
theorem terminalDegree_eq_four {T i : ℕ} (hi : 0 < i) (h : 24 * T ≤ i ^ 4) :
    terminalDegree T i = 4 := by
  apply le_antisymm _ (terminalDegree_spec T hi).1
  apply terminalDegree_le hi le_rfl
  rw [Nat.choose_symm_add, Nat.add_comm i 4]
  exact Nat.le_of_mul_le_mul_left
    (h.trans ((Nat.pow_le_pow_left (Nat.le_succ i) 4).trans (terminal_choose_lower 4 i)))
    (by decide : 0 < 24)

private theorem terminalDegree_prev {T i : ℕ} (hi : 0 < i)
    (h : 4 < terminalDegree T i) :
    (i + (terminalDegree T i - 1)).choose i < T := by
  by_contra! hc
  have := terminalDegree_le hi (by omega : 4 ≤ terminalDegree T i - 1) hc
  omega

/-- The small-index estimate δᵢ ≤ 4 T^(1/i), in integral form. -/
theorem terminalDegree_small {T i : ℕ} (hT : 0 < T) (hi : 0 < i) (hi' : i ≤ 3) :
    terminalDegree T i ^ i ≤ 4 ^ i * T := by
  rcases (terminalDegree_spec T hi).1.eq_or_lt with h | h
  · rw [← h]
    exact Nat.le_mul_of_pos_right _ hT
  have hf : i.factorial ≤ 4 ^ i := by interval_cases i <;> decide
  have hp := terminal_choose_lower i (terminalDegree T i - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ terminalDegree T i)] at hp
  exact hp.trans (Nat.mul_le_mul hf (terminalDegree_prev hi h).le)

/-- The sharper 8v in place of 9v follows by using the fifth row when i ≥ 5. -/
theorem terminalDegree_middle {T v i : ℕ} (hv : 24 * T ≤ v ^ 4)
    (hi : 4 ≤ i) (hiv : i ≤ v) : i * terminalDegree T i ≤ 8 * v := by
  rcases hi.eq_or_lt with rfl | hi'
  · have hd : terminalDegree T 4 ≤ v := by
      apply terminalDegree_le (by decide) hiv
      exact Nat.le_of_mul_le_mul_left
        (hv.trans ((Nat.pow_le_pow_left (Nat.le_succ v) 4).trans (terminal_choose_lower 4 v)))
        (by decide : 0 < 24)
    omega
  rcases (terminalDegree_spec T (by omega : 0 < i)).1.eq_or_lt with h | h
  · rw [← h]
    omega
  let j := terminalDegree T i - 1
  have hj : 4 ≤ j := by unfold j; omega
  have hc : i.choose 4 * j.choose 4 < T :=
    (terminal_vandermonde hi j).trans_lt (terminalDegree_prev (by omega) h)
  have hp : (i * j) ^ 4 ≤ (7 * v) ^ 4 := by
    rw [mul_pow, mul_pow]
    calc
      _ ≤ (125 * i.choose 4) * (256 * j.choose 4) :=
        Nat.mul_le_mul (choose_four_lower_five hi') (choose_four_lower hj)
      _ = 32000 * (i.choose 4 * j.choose 4) := by ring
      _ ≤ 32000 * T := Nat.mul_le_mul_left _ hc.le
      _ ≤ _ := by omega
  have hij := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp hp
  have hδ : terminalDegree T i = j + 1 := by unfold j; omega
  rw [hδ, Nat.mul_add, Nat.mul_one]
  omega

private theorem terminal_first_three {T : ℕ} (hT : 0 < T) :
    (∏ i ∈ Icc 1 3, terminalDegree T i) ≤ 4 ^ 3 * T ^ 2 := by
  have h₁ : terminalDegree T 1 ≤ 4 * T := by
    simpa using terminalDegree_small hT (i := 1) (by decide) (by decide)
  have h₂ : terminalDegree T 2 * terminalDegree T 3 ≤ 4 ^ 2 * T := by
    calc
      _ ≤ terminalDegree T 2 * terminalDegree T 2 :=
        Nat.mul_le_mul_left _ (terminalDegree_antitone T (by decide) (by decide))
      _ = terminalDegree T 2 ^ 2 := (sq _).symm
      _ ≤ _ := terminalDegree_small hT (by decide) (by decide)
  rw [prod_Icc_succ_top (show 1 ≤ 2 + 1 by decide),
    prod_Icc_succ_top (show 1 ≤ 1 + 1 by decide), Icc_self, prod_singleton, mul_assoc]
  calc
    _ ≤ (4 * T) * (4 ^ 2 * T) := Nat.mul_le_mul h₁ h₂
    _ = _ := by ring

private theorem terminal_weighted_product {T v i : ℕ} (hT : 0 < T) (hv : 24 * T ≤ v ^ 4)
    (hi : 3 ≤ i) (hiv : i ≤ v) :
    i.factorial * (∏ k ∈ Icc 1 i, terminalDegree T k) ≤ (8 * v) ^ i * T ^ 2 := by
  induction i, hi using Nat.le_induction with
  | base =>
    have hc : Nat.factorial 3 * 4 ^ 3 ≤ (8 * v) ^ 3 :=
      le_trans (by decide : Nat.factorial 3 * 4 ^ 3 ≤ (8 * 3) ^ 3)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hiv) 3)
    exact (Nat.mul_le_mul_left _ (terminal_first_three hT)).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hc)
  | succ n hn ih =>
    rw [Nat.factorial_succ, prod_Icc_succ_top (by omega)]
    calc
      _ = (n.factorial * ∏ k ∈ Icc 1 n, terminalDegree T k) *
          ((n + 1) * terminalDegree T (n + 1)) := by ring
      _ ≤ ((8 * v) ^ n * T ^ 2) * (8 * v) :=
        Nat.mul_le_mul (ih (by omega)) (terminalDegree_middle hv (by omega) hiv)
      _ = _ := by rw [pow_succ]; ring

private theorem terminal_factorial (v : ℕ) : v ^ v ≤ v.factorial * 4 ^ v := by
  calc
    _ ≤ (v + 1) ^ v := Nat.pow_le_pow_left (Nat.le_succ v) v
    _ ≤ v.factorial * (v + v).choose v := terminal_choose_lower v v
    _ ≤ v.factorial * 2 ^ (v + v) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = _ := by rw [← two_mul, pow_mul]; rfl

/-- The terminal product bound for any cutoff covering 24T. -/
theorem terminal_product_bound {T v w : ℕ} (hT : 4 ≤ T) (hv : 24 * T ≤ v ^ 4)
    (hw : v ≤ w) :
    (∏ i ∈ Icc 1 w, terminalDegree T i) ≤ 2 ^ (2 * w + 3 * v) * T ^ 2 := by
  have hv4 : 4 ≤ v := by
    by_contra! h
    have := Nat.pow_le_pow_left (show v ≤ 3 by omega) 4
    omega
  induction w, hw using Nat.le_induction with
  | base =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos v)
    calc
      _ ≤ (8 * v) ^ v * T ^ 2 := terminal_weighted_product (by omega) hv (by omega) le_rfl
      _ = 8 ^ v * v ^ v * T ^ 2 := by rw [mul_pow]
      _ ≤ 8 ^ v * (v.factorial * 4 ^ v) * T ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (terminal_factorial v))
      _ = v.factorial * ((8 * 4) ^ v * T ^ 2) := by rw [mul_pow]; ring
      _ = _ := by rw [show 2 * v + 3 * v = 5 * v by omega, pow_mul]; rfl
  | succ w hw ih =>
    have he : terminalDegree T (w + 1) = 4 :=
      terminalDegree_eq_four (Nat.succ_pos w) (hv.trans (Nat.pow_le_pow_left (by omega) 4))
    rw [prod_Icc_succ_top (by omega), he]
    calc
      _ ≤ (2 ^ (2 * w + 3 * v) * T ^ 2) * 4 := Nat.mul_le_mul_right 4 ih
      _ = _ := by rw [show 2 * (w + 1) + 3 * v = 2 * w + 3 * v + 2 by omega, pow_add]; ring

/-- Equation (terminal) of §2, exponentiated with the exact fourth-root cutoff. -/
theorem terminal_product {S T w : ℕ} (hS : 2 ≤ S) (hT : S ^ 2 ≤ T)
    (hw : terminalIndex T ≤ w) :
    (∏ i ∈ Icc 1 w, terminalDegree T i) ≤ 2 ^ (2 * w + 3 * terminalIndex T) * T ^ 2 :=
  terminal_product_bound ((Nat.pow_le_pow_left hS 2).trans hT) (terminalIndex_spec T) hw


/-- The original base-two logarithmic bound in §2. -/
theorem terminal_log_sum {T v w : ℕ} (hT : 4 ≤ T) (hv : 24 * T ≤ v ^ 4) (hw : v ≤ w) :
    (∑ i ∈ Icc 1 w, Real.logb 2 (terminalDegree T i)) ≤
      2 * (w : ℝ) + 3 * v + 2 * Real.logb 2 T := by
  have hp : ∀ i ∈ Icc 1 w, (0 : ℝ) < terminalDegree T i := by
    intro i hi
    have := (terminalDegree_spec T (mem_Icc.mp hi).1).1
    exact_mod_cast (show 0 < terminalDegree T i by omega)
  have ht : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have h : (∏ i ∈ Icc 1 w, (terminalDegree T i : ℝ)) ≤
      (2 : ℝ) ^ (2 * w + 3 * v) * (T : ℝ) ^ 2 := by
    exact_mod_cast terminal_product_bound hT hv hw
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (prod_pos hp) h
  rw [Real.logb_prod _ _ (fun i hi => (hp i hi).ne'),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at hl
  simpa using hl

end Thresholds
