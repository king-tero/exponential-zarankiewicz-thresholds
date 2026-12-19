import Thresholds.Terminal

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds

open Finset

/-- Evaluate the symmetric binomial coefficient by a product of just `min i d` factors. -/
private def blockChoose (i d : ℕ) : ℕ :=
  (max i d + 1).ascFactorial (min i d) / (min i d).factorial

private theorem blockChoose_eq (i d : ℕ) : blockChoose i d = (i + d).choose i := by
  unfold blockChoose
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  rcases le_total i d with h | h
  · rw [min_eq_left h, max_eq_right h, Nat.add_comm]
  · rw [min_eq_right h, max_eq_left h, Nat.choose_symm_add]

private def checkRuns (T w a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (a = w)
  | (b, d) :: rest =>
    decide (a < b ∧ 4 ≤ d ∧ T ≤ blockChoose (a + 1) d ∧
      (d = 4 ∨ blockChoose b (d - 1) < T)) && checkRuns T w b rest

/-- Runs are pairs of an inclusive right endpoint and the proposed degree.
Check feasibility on the left and minimality on the right of each run. -/
def validRuns (T w : ℕ) (runs : List (ℕ × ℕ)) : Bool :=
  checkRuns T w 0 runs

private def productFrom (a : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (b, d) :: rest => d ^ (b - a) * productFrom b rest

/-- Multiply the powers encoded by a list of consecutive runs starting at index one. -/
def runsProduct (runs : List (ℕ × ℕ)) : ℕ := productFrom 0 runs

private theorem degree_on_block {T a b d : ℕ} (hd : 4 ≤ d)
    (hl : T ≤ (a + 1 + d).choose (a + 1))
    (hr : d = 4 ∨ (b + (d - 1)).choose b < T)
    {i : ℕ} (hi : i ∈ Ico (a + 1) (b + 1)) :
    terminalDegree T i = d := by
  obtain ⟨hai, hib⟩ := mem_Ico.mp hi
  have hi' : 0 < i := by omega
  apply le_antisymm
  · exact (terminalDegree_antitone T (Nat.succ_pos a) hai).trans
      (terminalDegree_le (Nat.succ_pos a) hd hl)
  · rcases hr with rfl | hr
    · exact (terminalDegree_spec T hi').1
    apply le_trans _ (terminalDegree_antitone T hi' (Nat.le_of_lt_succ hib))
    by_contra! h
    have hT := (terminalDegree_spec T (show 0 < b by omega)).2
    exact hr.not_ge (hT.trans (Nat.choose_le_choose b (by omega)))

private theorem product_checkRuns (T w a : ℕ) (runs : List (ℕ × ℕ))
    (h : checkRuns T w a runs = true) :
    (∏ i ∈ Ico 1 (w + 1), terminalDegree T i) =
      (∏ i ∈ Ico 1 (a + 1), terminalDegree T i) * productFrom a runs := by
  induction runs generalizing a with
  | nil =>
    simp only [checkRuns, decide_eq_true_eq] at h
    rw [productFrom, h, mul_one]
  | cons run rest ih =>
    obtain ⟨b, d⟩ := run
    simp only [checkRuns, Bool.and_eq_true, decide_eq_true_eq, blockChoose_eq] at h
    obtain ⟨⟨hab, hd, hl, hr⟩, hrest⟩ := h
    have hblock : (∏ i ∈ Ico (a + 1) (b + 1), terminalDegree T i) = d ^ (b - a) := by
      rw [prod_congr rfl (fun _ hi => degree_on_block hd hl hr hi), prod_const, Nat.card_Ico,
        Nat.add_sub_add_right]
    rw [ih b hrest, ← prod_Ico_consecutive (terminalDegree T) (show 1 ≤ a + 1 by omega)
      (show a + 1 ≤ b + 1 by omega), hblock, mul_assoc, productFrom]

/-- The checker certifies the exact product of the least admissible terminal degrees. -/
theorem block_product_eq (T w : ℕ) (runs : List (ℕ × ℕ)) (h : validRuns T w runs = true) :
    (∏ i ∈ Finset.Icc 1 w, terminalDegree T i) = runsProduct runs := by
  have heq : Icc 1 w = Ico 1 (w + 1) := by
    ext i
    simp only [mem_Icc, mem_Ico, Nat.lt_succ_iff]
  rw [heq, product_checkRuns T w 0 runs h]
  simp [runsProduct]

end Thresholds
