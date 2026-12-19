import Thresholds.ColourDefs

/-! Parameters for the two variants of the colouring construction. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.App

def flexRows (S T : ℕ) := 2 * scaleU S T + scaleV T

def flexLevel (S J T : ℕ) : ℕ :=
  let w := flexRows S T
  ⌊(2 : ℝ)^(2*S + lowerCuts J + w) * (3/2)^cubicRows J *
    (5/6)^lowerCuts J * degreeProduct T w⌋₊

def adjusted (d S E : ℕ) := mainTarget d S + if 100*E ≤ S^3 then E else 2*E

end Thresholds.App

