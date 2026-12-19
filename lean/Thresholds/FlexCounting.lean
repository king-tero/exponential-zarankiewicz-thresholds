import Thresholds.AppCounting
import Thresholds.FlexBudget
import Thresholds.FlexScale
import Thresholds.FlexLimit

/-! Counting with an arbitrary prescribed number of edges, for fixed
uniformity, base size, forbidden size and counted pattern. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.App
open Filter Real Topology

variable {d S v t E T : ℕ}

/-- Directly usable with any parameters satisfying the two cost inequalities. -/
theorem counting_at (hd : 2 ≤ d) (hS : 32 ≤ S) (hT : mainTarget d S ≤ T)
    (hE : E + Colour.budget d S (2*S + lowerCuts S + flexRows S T) + 3 ≤ T)
    (ht : flexLevel S S T < t) (J : Finset (Finset (Fin v))) (hJ : ∀ e ∈ J, e.card = d)
    (he : J.card ≤ E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ F : Host n, (∀ e, F e → e.card = d) ∧ avoids F d S t ∧
      (1/(automorphisms J:ℝ)-ε)*(n:ℝ)^((v:ℝ) - (J.card:ℝ)/S) ≤ (copies J F:ℝ) :=
  counting_of_support (by omega) (supports_main hd hS hT hE ht J) hJ he hε

theorem adjusted_lower (d S E : ℕ) : mainTarget d S ≤ adjusted d S E :=
  Nat.le_add_right _ _

def patternLevel (d S E : ℕ) := flexLevel S S (adjusted d S E)

/-- There is no upper restriction on E. The threshold changes with the budget. -/
theorem flexible_counting (hd : 2 ≤ d) (hS : 800*d ≤ S)
    (ht : patternLevel d S E < t) (J : Finset (Finset (Fin v))) (hJ : ∀ e ∈ J, e.card = d)
    (he : J.card ≤ E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ F : Host n, (∀ e, F e → e.card = d) ∧ avoids F d S t ∧
      (1/(automorphisms J:ℝ)-ε)*(n:ℝ)^((v:ℝ) - (J.card:ℝ)/S) ≤ (copies J F:ℝ) := by
  have hT := adjusted_lower d S E
  have hw := (flex_parameters (by omega) ((target_lower hd).trans hT)).1
  exact counting_at hd (by omega) hT (flex_room hd hS hw) ht J hJ he hε

theorem pattern_bound (hd : 2 ≤ d) (hS : 2 ≤ S) (E : ℕ) :
    (patternLevel d S E : ℝ) ≤
      graphScaleBase^S * 2^(80 * √((adjusted d S E:ℝ)/(2*S))) := by
  simpa only [patternLevel, Nat.sub_self, pow_zero, one_mul] using
    flex_bound hS le_rfl ((target_lower hd).trans (adjusted_lower d S E))

/-- The little-o hypothesis controls the base of a sufficient exponential.
It never gives a uniform cutoff in n as the pattern varies. -/
theorem subcubic_level (hd : 2 ≤ d) {e : ℕ → ℕ}
    (he : Tendsto (fun S => (e S : ℝ)/(S:ℝ)^3) atTop (𝓝 0)) {c : ℝ}
    (hc : graphScaleBase < c) :
    ∀ᶠ S : ℕ in atTop, adjusted d S (e S) = mainTarget d S + e S ∧
      (patternLevel d S (e S) : ℝ) < c ^ S := by
  filter_upwards [adjusted_small d he, (factor_limit d he).eventually_lt_const hc,
    eventually_ge_atTop 2] with S hs h S2
  refine ⟨hs,(pattern_bound hd S2 (e S)).trans_lt ?_⟩
  have hb : 0 < graphScaleBase := by linarith [graphScaleBase_ge_four]
  have h' := pow_lt_pow_left₀ h (by positivity) (show S ≠ 0 by omega)
  rw [mul_pow, ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    div_mul_cancel₀ _ (by positivity : (S:ℝ) ≠ 0)] at h'
  exact h'

end Thresholds.App

