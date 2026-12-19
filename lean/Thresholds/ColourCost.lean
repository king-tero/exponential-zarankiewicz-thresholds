import Thresholds.ColourDefs

/-! Numerical probability bounds for the two cases of the colouring construction. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Colour

open Real Filter

theorem auxiliary_cost {q B P : ℕ} (hp : 2*P ≤ B-P) (hq : 2 ≤ q) :
    (P : ℝ) * 2 ^ P * (q : ℝ) ^ (-((B - P + 1 : ℕ) : ℝ)) ≤ 1 / (q : ℝ) := by
  have h : P * 2^P ≤ q^(B-P) := by
    calc
      _ ≤ 2^P * 2^P := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2^(2*P) := by rw [two_mul, pow_add]
      _ ≤ q^(B-P) := (Nat.pow_le_pow_right (by decide : 0 < 2) hp).trans
        (Nat.pow_le_pow_left hq _)
  have hq₀ : 0 < (q : ℝ) := by positivity
  rw [rpow_neg hq₀.le, rpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hq₀,
    one_mul, pow_succ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hq₀.le

theorem total_cost {q S : ℕ} (hq : 1600 ≤ q) :
    36 / √(q : ℝ) + (1 / (q : ℝ) + (q : ℝ)^(-((S : ℝ)^2)-2)) < 1 := by
  have h : (1600 : ℝ) ≤ q := by exact_mod_cast hq
  have hr : 40 ≤ √(q : ℝ) := le_sqrt_of_sq_le (by linarith)
  have he : (q : ℝ)^(-((S : ℝ)^2)-2) ≤ 1 / (q : ℝ) := by
    rw [one_div, ← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith [sq_nonneg (S : ℝ)])
  have hi : 1 / (q : ℝ) ≤ 1 / 1600 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
  exact (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 36) (by norm_num) hr)
    (add_le_add hi (he.trans hi))).trans_lt (by norm_num)

/-- After q absorbs the prefactor S T^S, every power left by the budget is available. -/
theorem fallback_cost_of_budget {d S E : ℕ} (hE : E + budget d S S + 2 ≤ 4*d*S^2) :
    ∀ᶠ q : ℕ in atTop, let T : ℕ := 4*d*S^2
      (q : ℝ)^(budget d S S) * ((S : ℝ)*(T : ℝ)^S*(q : ℝ)^(-((T : ℝ)+1))) ≤
        (q : ℝ)^(-(E : ℝ)-2) := by
  let T := 4*d*S^2
  filter_upwards [eventually_ge_atTop (S*T^S), eventually_ge_atTop 1] with q hq h1
  dsimp only
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast h1
  have hq₀ := zero_lt_one.trans_le hq₁
  have hc : (S : ℝ)*(T : ℝ)^S ≤ q := by exact_mod_cast hq
  have hb : (E : ℝ) + budget d S S + 2 ≤ T := by exact_mod_cast hE
  calc
    _ ≤ (q : ℝ)^(budget d S S) * ((q : ℝ)*(q : ℝ)^(-((T : ℝ)+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    _ = (q : ℝ)^((budget d S S : ℝ) + (1 + -((T : ℝ)+1))) := by
      rw [rpow_add hq₀, rpow_add hq₀, rpow_natCast, rpow_one]
    _ ≤ _ := rpow_le_rpow_of_exponent_le hq₁ (by linarith only [hb])

theorem fallback_budget {d S : ℕ} (hd : 2 ≤ d) (hS : 2 ≤ S) :
    S^2 + budget d S S + 2 ≤ 4*d*S^2 := by
  unfold budget
  rw [show S*(d-1)*S = (d-1)*S^2 by ring]
  nlinarith [Nat.mul_le_mul_right (S^2) hd, Nat.mul_le_mul_right (S^2) (Nat.sub_le d 1)]

theorem fallback_cost {d S : ℕ} (hd : 2 ≤ d) (hS : 2 ≤ S) :
    ∀ᶠ q : ℕ in atTop, let T : ℕ := 4*d*S^2
      (q : ℝ)^(budget d S S) * ((S : ℝ)*(T : ℝ)^S*(q : ℝ)^(-((T : ℝ)+1))) ≤
        (q : ℝ)^(-((S : ℝ)^2)-2) := by
  simpa only [Nat.cast_pow] using fallback_cost_of_budget (fallback_budget hd hS)

end Thresholds.Colour
