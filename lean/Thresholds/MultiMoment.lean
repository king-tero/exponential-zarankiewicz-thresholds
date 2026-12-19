import Thresholds.AppMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi
open Real

private theorem scaled_factorial {s b : ℕ} (hb : b ≤ s) {z : ℝ} (hz : 1 ≤ z) (m : ℕ) :
    (m.descFactorial b : ℝ) / z^b ≤
      1 + (2*(s : ℝ))^s + 2^s * ((m.descFactorial s : ℝ) / z^s) := by
  have hz₀ := zero_lt_one.trans_le hz
  have hm : (m : ℝ)^s ≤ (2*(s : ℝ))^s + 2^s * (m.descFactorial s : ℝ) := by
    exact_mod_cast App.pow_le_descFactorial_bound m s
  calc
    _ ≤ ((m : ℝ)/z)^b := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow m b)
        (by positivity)
    _ ≤ 1 + ((m : ℝ)/z)^s := by
      rcases le_total ((m : ℝ)/z) 1 with h | h
      · exact (pow_le_one₀ (by positivity) h).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ h hb).trans (le_add_of_nonneg_left zero_le_one)
    _ ≤ 1 + ((2*(s : ℝ))^s + 2^s * (m.descFactorial s : ℝ)) / z^s := by
      rw [div_pow]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hm (by positivity))
    _ ≤ _ := by
      rw [add_div, mul_div_assoc, ← add_assoc]
      exact add_le_add (add_le_add le_rfl (div_le_self (by positivity) (one_le_pow₀ hz))) le_rfl

/-- An extra factor A in the upper moment contributes A^(b/s) in order b. -/
private theorem moment_factor {s b v : ℕ} {p C : ℝ} (hs : 0 < s) (hb : b ≤ s)
    (hp : p ≤ s) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {X : Type} [Fintype X] {n : ℕ} {A : ℝ}, 0 < n → 1 ≤ A →
      Fintype.card X ≤ n^v → ∀ f : X → ℕ,
      ((∑ x, (f x).descFactorial s : ℕ) : ℝ) ≤ C * A * (n : ℝ)^((v : ℝ)-p+s) →
        ((∑ x, (f x).descFactorial b : ℕ) : ℝ) ≤
          D * A^((b : ℝ)/s) * (n : ℝ)^((v : ℝ)+b-p*b/s) := by
  refine ⟨1 + (2*(s : ℝ))^s + 2^s * C, by positivity, ?_⟩
  intro X _ n A hn hA hcard f hf
  let z := A^(1/(s : ℝ)) * (n : ℝ)^(1-p/s)
  have hs' : (0 : ℝ) < s := by positivity
  have hn' : (0 : ℝ) < n := by positivity
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le (one_le_rpow hA (by positivity))
    (one_le_rpow (Nat.one_le_cast.mpr hn)
      (sub_nonneg.mpr ((div_le_iff₀ hs').mpr (by rwa [one_mul]))))
  have hz₀ := zero_lt_one.trans_le hz
  have hscale (L : ℝ) (k : ℕ) :
      L * A^((k : ℝ)/s) * (n : ℝ)^((v : ℝ)+(1-p/s)*k) = L * (n : ℝ)^v * z^k := by
    unfold z
    rw [mul_pow, ← rpow_mul_natCast (zero_le_one.trans hA), rpow_add hn', rpow_natCast,
      rpow_mul_natCast hn'.le, show 1/(s : ℝ)*k = k/(s : ℝ) by ring]
    ring
  have htop := hscale C s
  rw [div_self hs'.ne', rpow_one, sub_mul, one_mul, div_mul_cancel₀ _ hs'.ne',
    show (v : ℝ)+(s-p) = (v : ℝ)-p+s by ring] at htop
  rw [htop, ← div_le_iff₀ (pow_pos hz₀ s), Nat.cast_sum, Finset.sum_div] at hf
  rw [show (v : ℝ)+b-p*b/s = (v : ℝ)+(1-p/s)*b by ring, hscale,
    ← div_le_iff₀ (pow_pos hz₀ b), Nat.cast_sum, Finset.sum_div]
  refine (Finset.sum_le_sum (s := Finset.univ) fun x _ => scaled_factorial hb hz (f x)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    add_mul, mul_assoc ((2 : ℝ)^s), mul_comm (Fintype.card X : ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity))
    (mul_le_mul_of_nonneg_left hf (by positivity))

/-- Transfer a falling-factorial moment bound to any lower order. The scale
of one value of f is n^(1-p/s), which is at least one. -/
theorem moment {s b v : ℕ} {p C : ℝ} (hs : 0 < s) (hb : b ≤ s) (hp : p ≤ s) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {X : Type} [Fintype X] {n : ℕ}, 0 < n → Fintype.card X ≤ n^v →
      ∀ f : X → ℕ, ((∑ x, (f x).descFactorial s : ℕ) : ℝ) ≤ C * (n : ℝ)^((v : ℝ)-p+s) →
        ((∑ x, (f x).descFactorial b : ℕ) : ℝ) ≤ D * (n : ℝ)^((v : ℝ)+b-p*b/s) := by
  obtain ⟨D,hD,h⟩ := moment_factor (v := v) hs hb hp hC
  refine ⟨D,hD,?_⟩
  intro X _ n hn hcard f hf
  simpa only [one_rpow, mul_one] using
    h hn le_rfl hcard f (by simpa only [mul_one] using hf)

/-- Uniform transfer with the extra parameter t, including the endpoint t = 1. -/
theorem moment_uniform {s b v : ℕ} {p C : ℝ} (hs : 0 < s) (hb : b ≤ s) (hp : p ≤ s)
    (hp0 : 0 ≤ p) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {X : Type} [Fintype X] {n t : ℕ}, 0 < n → 0 < t →
      Fintype.card X ≤ n^v → ∀ f : X → ℕ,
      ((∑ x, (f x).descFactorial s : ℕ) : ℝ) ≤
        C * (t : ℝ)^p * (n : ℝ)^((v : ℝ)-p+s) →
      ((∑ x, (f x).descFactorial b : ℕ) : ℝ) ≤
        D * (t : ℝ)^(p*b/s) * (n : ℝ)^((v : ℝ)+b-p*b/s) := by
  obtain ⟨D,hD,h⟩ := moment_factor (v := v) hs hb hp hC
  refine ⟨D,hD,?_⟩
  intro X _ n t hn ht hcard f hf
  simpa only [← rpow_mul (Nat.cast_nonneg t), ← mul_div_assoc] using
    h hn (one_le_rpow (Nat.one_le_cast.mpr ht) hp0) hcard f hf

end Thresholds.Multi
