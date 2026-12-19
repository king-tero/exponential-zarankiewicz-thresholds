import Thresholds.AppExtremal

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Filter Real

/-- Uniform in the number h of retained colours. Both the vertex labels and
the colour labels are chosen without replacement. -/
theorem prune_estimate (v e : ℕ) {S : ℕ} (hs : 2 ≤ S) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ H : ℕ, e ≤ H ∧ ∀ᶠ n : ℕ in atTop,
      ∀ q h : ℕ, H ≤ h → h ≤ q → (q : ℝ) ≤ (1+δ)*(1+δ)*(n : ℝ)^(1/(S : ℝ)) →
      ∀ m : ℕ, n.descFactorial v * h.descFactorial e ≤ m * q.descFactorial e →
        (1-ε) * (h : ℝ)^e * (n : ℝ)^((v : ℝ)-(e : ℝ)/S) ≤ (m : ℝ) := by
  let η := min (ε/2) (1/2)
  have hη : 0 < η := by unfold η; positivity
  have hη₁ : 0 ≤ 1-η := by linarith only [show η ≤ 1/2 from min_le_right _ _]
  have hε : 1-ε ≤ (1-η)^2 := by
    nlinarith only [show η ≤ ε/2 from min_le_left _ _, sq_nonneg η]
  obtain ⟨δ, hδ, hu, Q, hc⟩ := copy_estimate v hs (le_refl e) hη
  obtain ⟨A, hA⟩ := eventually_atTop.mp (descFactorial_lower e hη)
  refine ⟨δ, hδ, by linarith only [hu], max e (max A (Q+1)), le_max_left _ _, ?_⟩
  filter_upwards [hc] with n hn
  intro q h hh hhq hq m hm
  have hq₀ : 0 < q := by omega
  have hf : (1-η) * (n : ℝ)^((v : ℝ)-(e : ℝ)/S) ≤ (n.descFactorial v : ℝ) / (q : ℝ)^e := by
    rw [div_eq_mul_inv _ ((q : ℝ)^e), ← rpow_natCast (q : ℝ), ← rpow_neg (by positivity)]
    rw [← pow_two] at hq
    exact (hn q (by omega) hq).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
  have hm' : (n.descFactorial v : ℝ) * (h.descFactorial e : ℝ) ≤ (m : ℝ) * (q : ℝ)^e := by
    exact_mod_cast hm.trans (Nat.mul_le_mul_left m (Nat.descFactorial_le_pow q e))
  calc
    _ ≤ (1-η)^2 * (h : ℝ)^e * (n : ℝ)^((v : ℝ)-(e : ℝ)/S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε (by positivity)) (by positivity)
    _ = ((1-η) * (h : ℝ)^e) * ((1-η) * (n : ℝ)^((v : ℝ)-(e : ℝ)/S)) := by ring
    _ ≤ (h.descFactorial e : ℝ) * ((n.descFactorial v : ℝ) / (q : ℝ)^e) :=
      mul_le_mul (hA h (by omega)) hf (mul_nonneg hη₁ (by positivity)) (by positivity)
    _ = (n.descFactorial v : ℝ) * (h.descFactorial e : ℝ) / (q : ℝ)^e := by ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr hm'

end Thresholds.App
