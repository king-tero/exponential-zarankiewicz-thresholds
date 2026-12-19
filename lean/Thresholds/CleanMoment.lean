import Thresholds.Experiment
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Clean

variable {K A Ω : Type*} [Field K] [Fintype A] [Fintype Ω]

private noncomputable def hit {α : Type*} (S : Set α) : α → ℝ :=
  S.indicator (fun _ => 1)

private theorem sum_hit {α : Type*} [Fintype α] (S : Set α) :
    ∑ x, hit S x = (S.ncard : ℝ) := by
  classical
  simp only [hit, Set.indicator_apply, Finset.sum_boole, Set.ncard_eq_toFinset_card']
  congr 2
  ext x
  simp

private theorem avg_hit (S : Set Ω) : avg (hit S) = prob S := by
  rw [avg, prob, sum_hit, Nat.card_eq_fintype_card]

private theorem avg_sum (f : A → Ω → ℝ) :
    avg (fun ω => ∑ x, f x ω) = ∑ x, avg (f x) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

variable [Nonempty Ω]

/-- Pairwise inclusion probabilities suffice for the first two moments.
The diagonal contributes p instead of p² in the second moment. -/
theorem moments (X : Ω → Set A) (p M : ℝ) (hM : M = Fintype.card A * p) (hp : 0 ≤ p)
    (he : ∀ n : ℕ, n ≤ 2 → ∀ t : Fin n → A, Function.Injective t →
      prob (holds X t) = p ^ n) :
    avg (count X) = M ∧ avg (fun ω => (count X ω - M) ^ 2) ≤ M := by
  classical
  let I (x : A) (ω : Ω) := hit (X ω) x
  have hsum : count X = fun ω => ∑ x, I x ω := funext fun ω => (sum_hit (X ω)).symm
  have hone (x : A) : avg (I x) = p := by
    let t : Fin 1 → A := fun _ => x
    have hi : I x = hit (holds X t) := by
      funext ω
      simp [I, hit, Set.indicator_apply, holds, t]
    rw [hi, avg_hit, he 1 (by decide) t (Function.injective_of_subsingleton _), pow_one]
  have hpair (x y : A) : avg (fun ω => I x ω * I y ω) =
      p ^ 2 + if x = y then p - p ^ 2 else 0 := by
    by_cases h : x = y
    · subst y
      have hi : (fun ω => I x ω * I x ω) = I x := by
        funext ω
        by_cases hx : x ∈ X ω <;> simp [I, hit, Set.indicator_apply, hx]
      rw [hi, hone, ite_eq_left rfl]
      ring
    let t : Fin 2 → A := ![x, y]
    have hinj : Function.Injective t := by
      simp [Function.Injective, Fin.forall_fin_two, t, h, Ne.symm h]
    have hi : (fun ω => I x ω * I y ω) = hit (holds X t) := by
      funext ω
      by_cases hx : x ∈ X ω <;>
        simp [I, hit, Set.indicator_apply, holds, Fin.forall_fin_two, t, hx]
    rw [hi, avg_hit, he 2 (by decide) t hinj, ite_eq_right h, add_zero]
  have hfirst : avg (count X) = M := by
    rw [hsum, avg_sum I]
    simp [hone, hM]
  have hsecond : avg (fun ω => count X ω ^ 2) = M + M ^ 2 - M * p := by
    have hsq : (fun ω => count X ω ^ 2) = fun ω => ∑ x, ∑ y, I x ω * I y ω := by
      funext ω
      rw [hsum, pow_two, Finset.sum_mul_sum]
    rw [hsq, avg_sum (fun x ω => ∑ y, I x ω * I y ω)]
    simp_rw [avg_sum (fun y ω => I _ ω * I y ω), hpair]
    simp [Finset.sum_add_distrib, hM]
    ring
  have hvar : avg (fun ω => (count X ω - M) ^ 2) =
      avg (fun ω => count X ω ^ 2) - 2 * avg (count X) * M + M ^ 2 := by
    have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    simp only [avg, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  refine ⟨hfirst, ?_⟩
  rw [hvar, hsecond, hfirst]
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  linarith only [mul_nonneg hM0 hp]

/-- Charge each failed outcome to either the squared deviation of the original
size or the number of bad tuples. Both cutoffs are M/r. -/
theorem clean_tail (X : Ω → Set A) (H : Functions K A) (s : ℕ) (M r : ℝ)
    (hM : 0 < M) (hr : 0 < r) (hv : avg (fun ω => (count X ω - M) ^ 2) ≤ M)
    (hb : avg (badCount H s X) ≤ 35 * M / r ^ 2)
    (hd : ∀ ω, ∃ Y ⊆ X ω, Independent H s Y ∧ count X ω ≤ Y.ncard + badCount H s X ω) :
    prob ((cleanEvent H s M r X)ᶜ) ≤ r ^ 2 / M + 35 / r := by
  let E := (cleanEvent H s M r X)ᶜ
  let D (ω : Ω) := (count X ω - M) ^ 2
  let B := badCount H s X
  have hcharge (ω : Ω) : hit E ω * M ^ 2 ≤ r ^ 2 * D ω + r * M * B ω := by
    have h₁ : 0 ≤ r ^ 2 * D ω := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hB : 0 ≤ B ω := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h₂ : 0 ≤ r * M * B ω := mul_nonneg (mul_pos hr hM).le hB
    by_cases h : ω ∈ E
    · rw [hit, Set.indicator_of_mem h, one_mul]
      by_cases hx : |count X ω - M| ≤ M / r
      · have hbad : M / r < B ω := by
          by_contra! hsmall
          obtain ⟨Y, hY, hli, hsize⟩ := hd ω
          apply h
          refine ⟨Y, hY, ?_, hli⟩
          have hy : (Y.ncard : ℝ) ≤ count X ω := by
            unfold count
            exact_mod_cast Set.ncard_le_ncard hY
          change count X ω ≤ (Y.ncard : ℝ) + B ω at hsize
          rw [abs_le] at hx ⊢
          rw [mul_div_assoc]
          constructor <;> linarith only [hx.1, hx.2, hsmall, hsize, hy, div_pos hM hr]
        linarith only [h₁, mul_lt_mul_of_pos_left ((div_lt_iff₀ hr).mp hbad) hM]
      · have hs := pow_le_pow_left₀ hM.le ((div_lt_iff₀ hr).mp (lt_of_not_ge hx)).le 2
        rw [mul_pow, sq_abs, mul_comm] at hs
        exact hs.trans (le_add_of_nonneg_right h₂)
    · rw [hit, Set.indicator_of_notMem h, zero_mul]
      exact add_nonneg h₁ h₂
  have havg : prob E * M ^ 2 ≤ r ^ 2 * avg D + r * M * avg B := by
    have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    have h := div_le_div_of_nonneg_right
      (Finset.sum_le_sum (s := Finset.univ) (fun ω _ => hcharge ω)) hΩ.le
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at h
    rw [← avg_hit]
    unfold avg
    rw [div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact h
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hM)).mp
  apply havg.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hv (sq_nonneg r))
    (mul_le_mul_of_nonneg_left hb (mul_pos hr hM).le)).trans_eq
  field_simp

end Thresholds.Clean
