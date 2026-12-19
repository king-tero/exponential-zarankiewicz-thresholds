import Thresholds.MultiAsymptotic

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi
open Real

theorem tail_scale {s n v : ℕ} {p γ y : ℝ} (hn : 0 < n) (hy : 0 < y)
    (hg : (1-γ)*p = (s : ℝ)) :
    y^p * (n : ℝ)^((v : ℝ)-p+s) = (y/(n : ℝ)^γ)^p * (n : ℝ)^v := by
  have hn' : (0 : ℝ) < n := by positivity
  rw [show (v : ℝ)-p+s = v-γ*p by linarith only [hg], rpow_sub hn', rpow_natCast,
    div_rpow hy.le (by positivity), ← rpow_mul hn'.le]
  ring

theorem transition_scale {s b n v : ℕ} {p γ y : ℝ} (hs : 0 < s) (hn : 0 < n)
    (hy : 0 < y) (hg : (1-γ)*p = (s : ℝ)) :
    y^(p*b/s) * (n : ℝ)^((v : ℝ)+b-p*b/s) = (y/(n : ℝ)^γ)^(p*b/s) * (n : ℝ)^v := by
  have ht : (1-γ) * (p*b/s) = (b : ℝ) := by
    rw [← mul_div_assoc, ← mul_assoc, hg, mul_div_cancel_left₀ _ (by positivity)]
  rw [show (v : ℝ)+b-p*b/s = (v : ℝ)-p*b/s+b by ring]
  exact tail_scale hn hy ht

end Thresholds.Multi
