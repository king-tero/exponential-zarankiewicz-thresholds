import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Passing from an estimate on injective maps to the power law for copies. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App

open Real Filter Topology

theorem descFactorial_lower (v : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (1-δ)*(n : ℝ)^v ≤ (n.descFactorial v : ℝ) := by
  have hz : ∀ᶠ n : ℕ in atTop, (n : ℝ)^v ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    positivity
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hz).mp (isEquivalent_descFactorial v)
  filter_upwards [eventually_ge_atTop 1,
    h.eventually (le_mem_nhds (show 1-δ < 1 by linarith))] with n hn hr
  exact (le_div_iff₀ (by positivity : 0 < (n : ℝ)^v)).mp hr

private theorem copy_slack (e : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 1-ε ≤ (1-δ)^2 / ((1+δ)^2)^e := by
  let f (x : ℝ) := (1-x)^2 / ((1+x)^2)^e
  have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have h0 : 1-ε < f 0 := by simpa [f] using hε
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (hpos.and (((ge_mem_nhds (by norm_num : (0 : ℝ) < 1/2)).and
    (hf.eventually (le_mem_nhds h0))).filter_mono nhdsWithin_le_nhds)).exists

private theorem copy_error {e E : ℕ} (he : e ≤ E) {δ q : ℝ}
    (hδ : 0 < δ) (hq : 1 ≤ q) (hqδ : 2/δ ≤ q) :
    (1-δ) * q^(-(e : ℝ)) ≤ q^(-(e : ℝ)) - 2*q^(-((E : ℝ))-2) := by
  have hq₀ := zero_lt_one.trans_le hq
  have hδq : 2 / q^2 ≤ δ := by
    apply (div_le_iff₀ (by positivity)).mpr
    have := (div_le_iff₀ hδ).mp hqδ
    nlinarith [mul_le_mul_of_nonneg_left (show q ≤ q^2 by nlinarith) hδ.le]
  have he' : (e : ℝ) ≤ (E : ℝ) := by exact_mod_cast he
  have ht : q^(-((E : ℝ))-2) ≤ q^(-(e : ℝ)) / q^2 := by
    rw [← rpow_two q, ← rpow_sub hq₀]
    exact rpow_le_rpow_of_exponent_le hq (by linarith)
  have h : 2*q^(-((E : ℝ))-2) ≤ δ * q^(-(e : ℝ)) := by
    calc
      _ ≤ 2 * (q^(-(e : ℝ)) / q^2) := mul_le_mul_of_nonneg_left ht (by norm_num)
      _ = 2 / q^2 * q^(-(e : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδq (by positivity)
  linarith only [h]

theorem copy_estimate (v : ℕ) {e S E : ℕ} (hS : 2 ≤ S) (he : e ≤ E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∃ Q : ℕ, ∀ᶠ n : ℕ in atTop, ∀ q : ℕ,
      Q ≤ q → (q : ℝ) ≤ (1+δ)^2*(n : ℝ)^(1/(S : ℝ)) →
      (1-ε)*(n : ℝ)^((v : ℝ) - (e : ℝ)/S) ≤
        (n.descFactorial v : ℝ)*((q : ℝ)^(-(e : ℝ)) - 2*(q : ℝ)^(-((E : ℝ))-2)) := by
  obtain ⟨δ, hδ, hd, hslack⟩ := copy_slack e hε
  refine ⟨δ, hδ, hd, ⌈2/δ⌉₊ + 1, ?_⟩
  filter_upwards [descFactorial_lower v hδ, eventually_ge_atTop 1] with n hf hn
  intro q hq hqn
  have hn₀ : 0 < (n : ℝ) := by positivity
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hqδ : 2/δ ≤ (q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hqe : (q : ℝ)^e ≤ ((1+δ)^2)^e * (n : ℝ)^((e : ℝ)/S) := by
    have hS₀ : (S : ℝ) ≠ 0 := by exact_mod_cast (show S ≠ 0 by omega)
    have h := pow_le_pow_left₀ (by positivity) hqn e
    rw [mul_pow, ← rpow_mul_natCast hn₀.le, show 1/(S : ℝ)*e = (e : ℝ)/S by field_simp] at h
    exact h
  have hc : (1-ε) / (n : ℝ)^((e : ℝ)/S) ≤ (1-δ)^2 * (q : ℝ)^(-(e : ℝ)) := by
    rw [rpow_neg (by positivity), rpow_natCast, ← div_eq_mul_inv]
    refine (div_le_div_of_nonneg_right hslack (by positivity)).trans ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hqe
  calc
    _ = (1-ε) / (n : ℝ)^((e : ℝ)/S) * (n : ℝ)^v := by
      rw [rpow_sub hn₀, rpow_natCast]
      ring
    _ ≤ (1-δ)^2 * (q : ℝ)^(-(e : ℝ)) * (n : ℝ)^v :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((1-δ)*(n : ℝ)^v) * ((1-δ)*(q : ℝ)^(-(e : ℝ))) := by ring
    _ ≤ _ := mul_le_mul hf (copy_error he hδ hq₁ hqδ)
      (mul_nonneg (by linarith) (by positivity)) (by positivity)

end Thresholds.App
