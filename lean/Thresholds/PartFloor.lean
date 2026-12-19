import Thresholds.PartDefs
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Partite

open Filter Real Topology

theorem floor_growth (d : ℕ) (hd : 2 ≤ d) : Tendsto (fun n : ℕ => n/d) atTop atTop := by
  simpa only [inv_mul_eq_div, Nat.floor_div_eq_div] using
    tendsto_nat_floor_mul_atTop (d : ℝ)⁻¹ (by positivity)

theorem floor_scale {d : ℕ} {p c ε : ℝ} (hd : 2 ≤ d) (hc : 0 < c) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      (c * (d : ℝ)^(-p) - ε) * (n : ℝ)^p ≤ (c-η) * ((n/d : ℕ) : ℝ)^p := by
  have hl : Tendsto (fun n : ℕ => ((n/d : ℕ) : ℝ) / n) atTop (𝓝 (d : ℝ)⁻¹) := by
    simpa only [Function.comp_def, inv_mul_eq_div, Nat.floor_div_eq_div] using
      (tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ (d : ℝ)⁻¹)).comp
        tendsto_natCast_atTop_atTop
  let η := min (c/2) ((ε/2) / (d : ℝ)^(-p))
  refine ⟨η, by unfold η; positivity, ?_⟩
  have hgap : c * (d : ℝ)^(-p) - ε < (c-η) * (d : ℝ)⁻¹^p := by
    have hη : η * (d : ℝ)^(-p) ≤ ε/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    rw [inv_rpow (Nat.cast_nonneg _), ← rpow_neg (Nat.cast_nonneg _), sub_mul]
    linarith only [he, hη]
  have hh := (hl.rpow_const (p := p) (Or.inl (by positivity))).const_mul (c-η)
  filter_upwards [hh.eventually_const_lt hgap, eventually_gt_atTop 0] with n hn hn'
  rw [div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_div_assoc,
    lt_div_iff₀ (by positivity : 0 < (n : ℝ)^p)] at hn
  exact hn.le

theorem floor_transfer {d S h : ℕ} (hd : 2 ≤ d) (hS : 2 ≤ S) (hh : 0 < h)
    {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ((h : ℝ) * (d : ℝ)^((1 : ℝ)/S-d) - ε) * (n : ℝ)^((d : ℝ) - 1/(S : ℝ)) ≤
        ((h : ℝ) - η) * ((n/d : ℕ) : ℝ)^((d : ℝ) - 1/(S : ℝ)) := by
  -- Keep the original named argument for the partite bound.
  have _ := hS
  simpa only [neg_sub] using
    floor_scale (p := (d : ℝ) - 1/S) hd (by exact_mod_cast hh : 0 < (h : ℝ)) he

end Thresholds.Partite
