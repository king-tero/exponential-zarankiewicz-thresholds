import Thresholds.Experiment

/-! Sequential tests on independent uniform coordinates. The test at each
stage may depend on the entire history of the earlier coordinates. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo

open Thresholds.Clean
open scoped Classical

variable {A : ℕ → Type*} {n : ℕ} {p : ℝ}
variable (E : (i : ℕ) → ((j : Fin i) → A j) → Set (A i))

def hits (x : (j : Fin n) → A j) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ∈ E i (fun j => x (Fin.castLE i.isLt.le j))

theorem mem_hits {x : (j : Fin n) → A j} {i : Fin n} :
    i ∈ hits E x ↔ x i ∈ E i (fun j => x (Fin.castLE i.isLt.le j)) := by
  simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and]

theorem hits_succ (x : (j : Fin (n + 1)) → A j) :
    (hits E x).card = (hits E (n := n) (fun i => x i.castSucc)).card +
      if x (Fin.last n) ∈ E n (fun i => x i.castSucc) then 1 else 0 := by
  unfold hits
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  rfl

def mark {α : Type*} (S : Set α) (a : α) : ℝ := if a ∈ S then 1 else 0

theorem sum_mark {α : Type*} [Fintype α] (S : Set α) :
    ∑ a, mark S a = (S.ncard : ℝ) := by
  simp only [mark, Finset.sum_boole, Set.ncard_eq_toFinset_card']
  congr 2
  ext a
  simp

theorem prob_slice {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α × β ≃ γ) (S : Set γ) :
    prob S = (∑ b, prob {a | e (a, b) ∈ S}) / Nat.card β := by
  unfold prob
  simp_rw [← sum_mark]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right, ← Nat.card_congr e,
    Nat.card_prod, Nat.cast_mul, ← Finset.sum_div]
  have hmark (a : α) (b : β) : mark S (e (a, b)) = mark {a | e (a, b) ∈ S} a := rfl
  simp_rw [hmark]
  ring

theorem prob_le_one {α : Type*} [Finite α] [Nonempty α] (S : Set α) : prob S ≤ 1 := by
  unfold prob
  rw [div_le_iff₀ (by exact_mod_cast Nat.card_pos (α := α) : (0 : ℝ) < Nat.card α), one_mul]
  exact_mod_cast S.ncard_le_card

private def atLeast (n r : ℕ) : Set ((j : Fin n) → A j) :=
  {x | r ≤ (hits E x).card}

private theorem no_hits (r : ℕ) : prob (atLeast E 0 (r + 1)) = 0 := by
  have h : atLeast E 0 (r + 1) = ∅ := by
    ext x
    simp [atLeast, hits]
  rw [h]
  simp [prob]

variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

private theorem hits_step (hp : 0 ≤ p) (h : ∀ y, prob (E n y) ≤ p) (r : ℕ) :
    prob (atLeast E (n + 1) (r + 1)) ≤ prob (atLeast E n (r + 1)) + p * prob (atLeast E n r) := by
  let e : A n × ((j : Fin n) → A j) ≃ ((j : Fin (n + 1)) → A j) :=
    Fin.snocEquiv (fun j : Fin (n + 1) => A j)
  have he (a : A n) (y : (j : Fin n) → A j) :
      (hits E (e (a, y))).card = (hits E y).card + if a ∈ E n y then 1 else 0 := by
    have hprefix : (fun i : Fin n => e (a, y) i.castSucc) = y :=
      funext fun i => Fin.snoc_castSucc (α := fun j : Fin (n + 1) => A j) a y i
    have hlast : e (a, y) (Fin.last n) = a :=
      Fin.snoc_last (α := fun j : Fin (n + 1) => A j) a y
    rw [hits_succ, hprefix, hlast]
  have hslice (y : (j : Fin n) → A j) :
      prob {a | e (a, y) ∈ atLeast E (n + 1) (r + 1)} ≤
        mark (atLeast E n (r + 1)) y + p * mark (atLeast E n r) y := by
    by_cases hu : r + 1 ≤ (hits E y).card
    · have hv : r ≤ (hits E y).card := by omega
      simp only [mark, atLeast, Set.mem_ofPred_eq, hu, hv, ↓reduceIte, mul_one]
      exact (prob_le_one _).trans (le_add_of_nonneg_right hp)
    by_cases hv : r ≤ (hits E y).card
    · have hset : {a | e (a, y) ∈ atLeast E (n + 1) (r + 1)} = E n y := by
        ext a
        change r + 1 ≤ (hits E (e (a, y))).card ↔ a ∈ E n y
        rw [he]
        by_cases ha : a ∈ E n y <;> simp [ha, hu, hv]
      rw [hset]
      simpa only [mark, atLeast, Set.mem_ofPred_eq, hu, hv, ↓reduceIte, mul_one, zero_add] using h y
    have hset : {a | e (a, y) ∈ atLeast E (n + 1) (r + 1)} = ∅ := by
      ext a
      change r + 1 ≤ (hits E (e (a, y))).card ↔ False
      rw [he, iff_false]
      split <;> omega
    rw [hset]
    simp only [mark, atLeast, Set.mem_ofPred_eq, hu, hv, ↓reduceIte, mul_zero, zero_add]
    simp [prob]
  rw [prob_slice e]
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => hslice y))
    (Nat.cast_nonneg _)).trans_eq
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_mark, sum_mark]
  unfold prob
  ring

/-- Pascal's recurrence counts the possible positions of r hits, including
the zero bound when there are fewer than r trials. -/
theorem hits_choose (hp : 0 ≤ p) (h : ∀ i < n, ∀ y, prob (E i y) ≤ p) (r : ℕ) :
    prob {x : (j : Fin n) → A j | r ≤ (hits E x).card} ≤ n.choose r * p ^ r := by
  change prob (atLeast E n r) ≤ _
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simpa using prob_le_one (atLeast E 0 0)
    | succ r => simp [no_hits]
  | succ n ih =>
    cases r with
    | zero => simpa using prob_le_one (atLeast E (n + 1) 0)
    | succ r =>
      have ih' := ih (fun i hi => h i (by omega))
      apply (hits_step E hp (h n (by omega)) r).trans
      apply (add_le_add (ih' (r + 1)) (mul_le_mul_of_nonneg_left (ih' r) hp)).trans_eq
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring

theorem many_hits (hp : 0 ≤ p) (h : ∀ i < n, ∀ y, prob (E i y) ≤ p) (r : ℕ) :
    prob {x : (j : Fin n) → A j | r ≤ (hits E x).card} ≤ 2 ^ n * p ^ r := by
  apply (hits_choose E hp h r).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow n r) (pow_nonneg hp r)

theorem any_hit (hp : 0 ≤ p) (h : ∀ i < n, ∀ y, prob (E i y) ≤ p) :
    prob {x : (j : Fin n) → A j | (hits E x).Nonempty} ≤ n * p := by
  simpa only [← Finset.card_pos, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero,
    Nat.choose_one_right, pow_one] using hits_choose E hp h 1

end Thresholds.Geo
end
