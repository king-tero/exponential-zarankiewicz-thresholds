import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Thresholds

/-- The two error estimates for the flag count. -/
def circuitEta (l : ℝ) : ℝ :=
  if l < 100 then l ^ 2 / 2 + 2 else 48 / 5 * l * Real.sqrt l

/-- Add the coefficient choices and the maximal possible value of A. -/
def circuitError (l : ℝ) : ℝ :=
  circuitEta l + (l - 1) + (l / 2 - 1)

def circuitPhi (A D₀ L₀ : ℝ) : ℝ := A * (D₀ - L₀) - A ^ 2 / 2

def circuitPsi (A k : ℝ) : ℝ := A * min k A / 2

/-- Flag count, dependence coefficients, coordinate choices, containment and normalization. -/
def rawCircuit (l S k c Δ b D P L₀ : ℝ) : ℝ :=
  let D₀ := l / 2
  let ε := D₀ - c
  let A := D₀ - k
  k * A + A ^ 2 / 2 + 3 * D₀ * ε -
    max (Δ - 3 * ε) 0 / (2 * D₀) * A * min k A + circuitEta l +
    (l - 1) + L₀ * k + (b - L₀) * c - D * (l - 1) + P * (Δ - 1) - S

/-- The normalized exponent in (13). -/
def circuitExponent (l S k c Δ b D P L₀ : ℝ) : ℝ :=
  let D₀ := l / 2
  let ε := D₀ - c
  let A := D₀ - k
  (-(D - S) * (D₀ - 1) + circuitPhi A D₀ L₀ + P * (Δ - 1) -
    max (Δ - 3 * ε) 0 / D₀ * circuitPsi A k -
    (b - L₀ - 3 * D₀) * ε + circuitEta l + (l - 1))

theorem circuit_identity {l S k c Δ b D P L₀ : ℝ} (hb : b = S + D) :
    rawCircuit l S k c Δ b D P L₀ = circuitExponent l S k c Δ b D P L₀ := by
  rw [hb]
  unfold rawCircuit circuitExponent circuitPhi circuitPsi
  ring

theorem circuit_phi_le {D₀ k L₀ : ℝ} (hk : k ≤ D₀)
    (hL : D₀ / 2 ≤ L₀) (hkL : k ≤ L₀ + 1) :
    circuitPhi (D₀ - k) D₀ L₀ ≤ circuitPsi (D₀ - k) k + (D₀ - k) := by
  have hA := sub_nonneg.mpr hk
  unfold circuitPhi circuitPsi
  rcases le_total k (D₀ - k) with h | h
  · rw [min_eq_left h]
    linarith only [hA, mul_le_mul_of_nonneg_left hL hA]
  · rw [min_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left hkL hA]

theorem circuit_psi_le {D₀ k P : ℝ} (hk : k ≤ D₀) (hP : D₀ / 8 ≤ P)
    (hD₀ : 0 ≤ D₀) :
    circuitPsi (D₀ - k) k ≤ P * D₀ := by
  unfold circuitPsi
  calc
    _ ≤ D₀ ^ 2 / 8 := by
      linarith only [mul_le_mul_of_nonneg_left (min_le_left k (D₀ - k)) (sub_nonneg.mpr hk),
        sq_nonneg (D₀ - 2 * k)]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hP hD₀]

private theorem circuit_saving {D₀ k L₀ P Δ ε : ℝ}
    (hD₀ : 0 < D₀) (hk : k ≤ D₀) (hL : D₀ / 2 ≤ L₀) (hkL : k ≤ L₀ + 1)
    (hP : D₀ / 8 ≤ P) (he : 0 ≤ ε) (hΔ : Δ ≤ D₀ + ε) :
    circuitPhi (D₀ - k) D₀ L₀ - max (Δ - 3 * ε) 0 / D₀ * circuitPsi (D₀ - k) k +
        P * Δ ≤ P * D₀ + 3 * P * ε + (D₀ - k) := by
  let θ := max (Δ - 3 * ε) 0 / D₀
  have hθ : θ ≤ 1 := by
    apply (div_le_iff₀ hD₀).2
    exact max_le (by linarith) (by linarith)
  have hpaid : P * Δ ≤ θ * P * D₀ + 3 * P * ε := by
    have hP0 : 0 ≤ P := by linarith
    have hcancel : θ * D₀ = max (Δ - 3 * ε) 0 := div_mul_cancel₀ _ hD₀.ne'
    rw [mul_right_comm θ P D₀, hcancel]
    linarith only [mul_le_mul_of_nonneg_right (le_max_left (Δ - 3 * ε) 0) hP0]
  have hmix := mul_le_mul_of_nonneg_left (circuit_psi_le hk hP hD₀.le) (sub_nonneg.mpr hθ)
  linarith only [circuit_phi_le hk hL hkL, hpaid, hmix]

theorem circuit_reduction {l S k c Δ b D P L₀ w : ℝ} (hl : 4 ≤ l)
    (hk : 1 ≤ k) (hkc : k ≤ c) (hc : c ≤ l / 2) (hΔ : Δ ≤ l - c)
    (hL : l / 4 ≤ L₀) (hkL : k ≤ L₀ + 1) (hP : l / 16 ≤ P)
    (hB : 3 * (l / 2) + 3 * P ≤ b - L₀) (hD : D = S + P + w) :
    circuitExponent l S k c Δ b D P L₀ ≤ -w * (l / 2 - 1) + circuitError l := by
  have he := sub_nonneg.mpr hc
  have hs := circuit_saving (D₀ := l / 2) (Δ := Δ) (P := P) (by linarith)
    (hkc.trans hc) (by linarith) hkL (by linarith) he (by linarith)
  rw [hD]
  simp only [circuitExponent, circuitError]
  linarith only [hs, mul_le_mul_of_nonneg_right hB he, hk]

/-- The short estimate also holds for nonintegral lengths strictly below 100. -/
theorem circuit_absorption {l S w : ℝ} (hl : 4 ≤ l) (hlS : l ≤ S)
    (hw : 21 * Real.sqrt S ≤ w) :
    -w * (l / 2 - 1) + circuitError l ≤ -(l * Real.sqrt S) / 20 := by
  have hl0 : 0 ≤ l := by linarith
  have hw' := mul_le_mul_of_nonneg_right hw (show 0 ≤ l / 2 - 1 by linarith)
  have hscale := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlS) hl0
  unfold circuitError circuitEta
  split <;> rename_i h
  · have h2 : 2 ≤ Real.sqrt l := Real.le_sqrt_of_sq_le (by linarith)
    have h10 : Real.sqrt l ≤ 10 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
    have hshort : l + 3 ≤ 52 / 5 * Real.sqrt l := by
      linarith only [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h10),
        Real.sq_sqrt hl0, h10]
    linarith only [hw', hscale, mul_le_mul_of_nonneg_left hshort hl0,
      mul_nonneg (sub_nonneg.mpr hl) (Real.sqrt_nonneg S)]
  · have h10 : 10 ≤ Real.sqrt l := Real.le_sqrt_of_sq_le (by linarith)
    linarith only [hl, hw', hscale, mul_le_mul_of_nonneg_left h10 hl0,
      mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (Real.sqrt_nonneg S),
      Real.sqrt_nonneg S]

theorem circuit_bound {l S k c Δ b D P L₀ w : ℝ}
    (hl : 4 ≤ l) (hlS : l ≤ S) (hk : 1 ≤ k) (hkc : k ≤ c) (hc : c ≤ l / 2)
    (hΔ : Δ ≤ l - c) (hL : l / 4 ≤ L₀) (hkL : k ≤ L₀ + 1) (hP : l / 16 ≤ P)
    (hB : 3 * (l / 2) + 3 * P ≤ b - L₀) (hb : b = S + D) (hD : D = S + P + w)
    (hw : 21 * Real.sqrt S ≤ w) :
    rawCircuit l S k c Δ b D P L₀ ≤ -(l * Real.sqrt S) / 20 := by
  rw [circuit_identity hb]
  exact (circuit_reduction hl hk hkc hc hΔ hL hkL hP hB hD).trans (circuit_absorption hl hlS hw)

end Thresholds

end
