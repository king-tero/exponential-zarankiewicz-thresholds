import Thresholds.ColourTheorem
import Thresholds.FlexDefs

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App

open Thresholds.Colour Thresholds.Geo Thresholds.Clean Filter Real

/-- For fixed parameters, the prefactor in the failure probability costs one power of q. -/
theorem fixed_cost {b w T m E : ℕ} (hE : E + m + 3 ≤ T) :
    ∀ᶠ q : ℕ in atTop, (q : ℝ)^m * Geo.failure q b w T ≤ (q : ℝ)^(-(E : ℝ)-2) := by
  refine eventually_atTop.mpr ⟨1 + b * 4^b * degreeProduct T w, fun q hq => ?_⟩
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq₀ := zero_lt_one.trans_le hq₁
  have hc : 1 + (b : ℝ) * 4^b * degreeProduct T w ≤ q := by exact_mod_cast hq
  have hf : Geo.failure q b w T ≤ (q : ℝ) * (q : ℝ)^(-(T : ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [Geo.failure, add_mul, one_mul]
    exact add_le_add_left (rpow_le_rpow_of_exponent_le hq₁
      (by linarith [Nat.cast_nonneg (α := ℝ) T])) _
  refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (q : ℝ)^m)).trans ?_
  rw [← mul_assoc, ← pow_succ, ← rpow_natCast, ← rpow_add hq₀, Nat.cast_succ]
  have he : (E : ℝ) + m + 3 ≤ T := by exact_mod_cast hE
  exact rpow_le_rpow_of_exponent_le hq₁ (by linarith only [he])

/-- With fixed d and S, keep the target-dependent exponent for the subsequent
random choice of a functional on a single good vertex set. -/
theorem fixed_main_at {d S E T : ℕ} (hd : 2 ≤ d) (hS : 32 ≤ S)
    (ht : mainTarget d S ≤ T)
    (hE : E + Colour.budget d S (2*S + lowerCuts S + flexRows S T) + 3 ≤ T) :
    ∀ᶠ q : ℕ in atTop, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K = q →
      let B := yCount S S
      let R := cubicRows S
      let w := flexRows S T
      ∃ U : Set (Point K (R+w) B), sizeOK q S U.ncard ∧
        prob {G : Paint K (MainEq K B R w) d |
          ¬ Colour.fits (paint (vertex K B R w) G) U d S (flexLevel S S T)} ≤
          2 * (q : ℝ)^(-(E : ℝ)-2) := by
  filter_upwards [fixed_cost (b := 2*S + lowerCuts S + flexRows S T)
    (w := flexRows S T) hE, eventually_gt_atTop (2*S), eventually_ge_atTop (d-1),
    eventually_ge_atTop 6400] with q hcost hq hdq hbig
  intro K _ _ _ hcard B R w
  subst q
  let : Finite (Paint K (MainEq K B R w) d) := Module.finite_of_finite K
  have hM : yCount S S + cubicRows S = 2*S + lowerCuts S := by
    have h := yCount_sum (S := S) le_rfl 0
    omega
  have he : flexRows S T = extra S T (cubicRows S) := by
    have hr : 0 < cubicRows S := Nat.ceil_pos.mpr (by positivity)
    rw [flexRows, extra, ite_eq_right hr.ne']
  obtain ⟨_,hB,hT,_,_⟩ := construction_sizes hd hS (K := S) le_rfl
  have hl : flexLevel S S T = ⌊width (yCount S S) (cubicRows S) (lowerCuts S)
      (flexRows S T) T⌋₊ := by
    rw [flexLevel, width, hM]
  have hb := spoilt_bound (B := yCount S S) K hd (by omega) hdq (by omega)
    (by omega) hB (by rw [hM]; exact hT.trans ht) he
  rw [← hl, hM] at hb
  have hu : 21 * √(S : ℝ) ≤ flexRows S T := by
    unfold flexRows
    push_cast
    exact ordinary_w_ge (by omega) ((target_lower hd).trans ht)
  have hv := (vertex_errors_at K (T := T) hd hS le_rfl hu hq).trans_lt (few_bad hbig)
  obtain ⟨a,ha,hp'⟩ := good_slice (by positivity) hv (hb.trans hcost)
  obtain ⟨⟨U,hU,hc,hi⟩,hok⟩ := not_not.mp ha
  refine ⟨U,hc,(prob_mono ?_).trans hp'⟩
  exact fun _ hx => ⟨hok,U,hU,hi,hx⟩

theorem fixed_main {d S E : ℕ} (hd : 2 ≤ d) (hS : 32 ≤ S)
    (hw : extensionRows d S ≤ 4*S)
    (hE : E + Colour.budget d S (2*S + lowerCuts S + extensionRows d S) + 3 ≤ mainTarget d S) :
    ∀ᶠ q : ℕ in atTop, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K = q →
      let B := yCount S S
      let R := cubicRows S
      let w := extensionRows d S
      ∃ U : Set (Point K (R+w) B), sizeOK q S U.ncard ∧
        prob {G : Paint K (MainEq K B R w) d |
          ¬ Colour.fits (paint (vertex K B R w) G) U d S (level d S)} ≤
          2 * (q : ℝ)^(-(E : ℝ)-2) := by
  have h : level d S = flexLevel S S (mainTarget d S) := by
    rw [level, ite_eq_left ⟨hS,hw⟩]
    rfl
  rw [h]
  exact fixed_main_at hd hS le_rfl hE

end Thresholds.App
