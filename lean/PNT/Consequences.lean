/-
Adapted from PrimeNumberTheoremAnd/Consequences.lean
by the Prime Number Theorem and More contributors, including Alex Kontorovich
and Terence Tao, revision c39a751132c88b6e8080b74c74023fd95b3d8be0.
Licensed under Apache 2.0. See LICENSE and CITATION.cff.
This standalone version selects the proof of the weak prime number theorem,
removes blueprint metadata and adapts the source for Lean 4.34.1.
-/
import PNT.Wiener
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

set_option autoImplicit false
set_option warningAsError true

namespace PNT

open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

theorem WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Finset.sum_erase_add _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := (isLittleO_log_rpow_atTop Real.zero_lt_one).tendsto_div_nhds_zero
  simp only [rpow_one] at this
  exact Tendsto.comp this tendsto_natCast_atTop_atTop

/-- An alternate form of the Weak PNT. -/
theorem WeakPNT'' : ψ ~[atTop] (fun x ↦ x) := by
  apply IsEquivalent.trans (v := fun x ↦ (⌊x⌋₊ : ℝ)) _ isEquivalent_nat_floor
  apply isEquivalent_of_tendsto_one
  change Tendsto (fun x : ℝ => ψ x / ⌊x⌋₊) atTop (nhds 1)
  simp_rw [Chebyshev.psi_eq_sum_Icc]
  exact WeakPNT'.comp (show Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop from tendsto_nat_floor_atTop)

/-- `√x · log x = o(x)` as `x → ∞`. -/
theorem isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert! isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2 with x
      rw [div_sqrt, sqrt_eq_rpow]
  exact this

theorem chebyshev_asymptotic : θ ~[atTop] id := by
  rw [← sub_sub_self ψ θ]
  refine WeakPNT''.sub_isLittleO (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · simpa only [mul_assoc] using! isLittleO_sqrt_mul_log.const_mul_left 2

end PNT
