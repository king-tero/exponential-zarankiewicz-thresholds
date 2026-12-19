import Thresholds.FlagData

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Flag

variable {l : ℕ}

def fibreExponent (p : Params l) (k c : ℕ) : ℝ :=
  let t := (k : ℝ) + p.z.val - p.j.val
  (p.z.val : ℝ) * ((l : ℝ) - 2 * c) +
    flagSupport p.k'.val p.j'.val p.z.val (((l : ℝ) - p.H.val) / 2) +
    ((l : ℝ) - k) * ((k : ℝ) - p.k'.val) +
    flagIsotropic ((l : ℝ) - 2 * t) ((c : ℝ) - t) + ((c : ℝ) - t)

end Thresholds.Flag
end

