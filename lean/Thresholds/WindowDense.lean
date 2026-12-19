import Thresholds.WindowMean

/-! Uniform control of the contribution from high columns. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Window

open Real Finset

private theorem combine_step {n a b : ℕ} {z w T R E : ℝ}
    (hn : 0 < n) (hw : 0 < w) :
    (n:ℝ)^b*(z*w*w^b)^a * (n*T + R/w + n*(E/(n*w))) =
      (n:ℝ)^(b+1)*(z*w^(b+1))^a*(T+(E+R)/(n*w)) := by
  rw [pow_succ' w, mul_assoc z, pow_succ (n:ℝ)]
  field_simp
  ring

theorem dense_bound {a b s : ℕ} {L : ℝ} (hb : b < s) (ha : s < a) (hL : 0 < L) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y] {A : X → Y → Prop}
      {n t : ℕ} {w z : ℝ}, 0 < n → 0 < w → 0 < z → Fintype.card X ≤ n →
      (t:ℝ) ≤ z*w^s → sparse A s t → (∀ y, (n:ℝ)*w/L+s ≤ rows A y) →
      (count A b a:ℝ) ≤ (n:ℝ)^b*(z*w^b)^a *
        (((Fintype.card Y:ℝ)/z)^((a:ℝ)*((s:ℝ)-b)/s)+E/(n*w)) := by
  classical
  induction b generalizing s with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro X Y _ _ A n t w z _ _ hz _ _ _ _
    have hs : (s:ℝ) ≠ 0 := by positivity
    rw [count_zero, pow_zero, pow_zero, mul_one, one_mul, Nat.cast_zero,
      sub_zero, mul_div_cancel_right₀ _ hs, Real.rpow_natCast, zero_div, add_zero, ← mul_pow,
      mul_div_cancel₀ _ hz.ne']
    exact_mod_cast Nat.descFactorial_le_pow _ _
  | succ b ih =>
    cases s with
    | zero => omega
    | succ k =>
      have hk : 0 < k := by omega
      have hs : 2 ≤ k+1 := by omega
      obtain ⟨E,hE,hc⟩ := ih (s:=k) (by omega) (by omega)
      let q : ℝ := (a:ℝ)*((k:ℝ)-b)/k
      have hq : 1 ≤ q := scale_ge (by omega : k < a) (by omega : b < k)
      have hq' : 0 ≤ q := zero_le_one.trans hq
      refine ⟨E+loss (k+1) L q, by unfold loss; positivity, ?_⟩
      intro X Y _ _ A n t w z hn hw hz hX ht h hr
      have ht' : (t:ℝ) ≤ z*w*w^k := by rw [mul_assoc, ← pow_succ']; exact ht
      let f (x : X) : ℝ := ((cols A x:ℝ)/(z*w))^q

      have bound (x : X) : (count (step A x) b a:ℝ) ≤
          (n:ℝ)^b*(z*w*w^b)^a * (f x+E/(n*w)) := by
        have hr' (y : {y : Y // A x y}) : (n:ℝ)*w/L+k ≤ rows (step A x) y := by
          have h1 := (Nat.cast_le (α := ℝ)).mpr (rows_step A x y)
          have h2 := hr y.val
          rw [Nat.cast_add, Nat.cast_one] at h1 h2
          linarith only [h1,h2]
        have hrow := (Fintype.card_subtype_le (fun r : X => r ≠ x)).trans hX
        have hy : Fintype.card {y : Y // A x y} = cols A x :=
          Set.fintypeCard_eq_ncard {y | A x y}
        have stepB := hc hn hw (mul_pos hz hw) hrow ht' (step_sparse h x) hr'
        rw [hy] at stepB
        exact stepB
      have hm := normalized_mean hs hn hL hw hz hX ht h hr hq
      have hqeq : q = (a:ℝ)*(((k+1:ℕ):ℝ)-(b+1:ℕ))/(((k+1:ℕ):ℝ)-1) := by
        simp [q]
      have hcq := scaled_power hs (by positivity : 0 ≤ (Fintype.card Y:ℝ)/z) a (b+1)
      rw [← hqeq] at hcq
      rw [hcq] at hm
      rw [count_step, Nat.cast_sum]
      refine (sum_le_sum (s := univ) fun x _ => bound x).trans ?_
      rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← combine_step hn hw]
      exact mul_le_mul_of_nonneg_left (add_le_add hm (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hX) (by positivity))) (by positivity)

end Thresholds.Window

