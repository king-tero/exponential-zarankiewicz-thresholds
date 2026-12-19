import Thresholds.CrossoverData

/-! Exact comparisons on the finite ranges in `finite.py`. The width is the integer
part of the stated rational expression, with the ordinary small-size fallback. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds
open Crossover

variable {s : ℕ}

theorem sided_crossover_factorial (hs : 2 ≤ s) (ht : s ≤ 4900) :
    crossoverWidth false s < (s - 1).factorial ↔ 51 ≤ s := by
  by_cases h : 51 ≤ s
  · have hc : validSpan false 0 true 51 4900 sidedFactorialAbove = true := by decide +kernel
    exact iff_of_true ((span_iff _ (by decide) (by decide) hc h ht).mpr rfl) h
  · have hc : validSpan false 0 false 2 50 sidedFactorialBelow = true := by decide +kernel
    have hh := span_iff _ (by decide) (by decide) hc hs (by omega)
    exact iff_of_false (fun hl => Bool.false_ne_true (hh.mp hl)) h

theorem sided_crossover_power (hs : 2 ≤ s) (ht : s ≤ 4900) :
    crossoverWidth false s < 3 ^ s ↔ 1318 ≤ s := by
  by_cases h : 1318 ≤ s
  · have hc : validSpan false 3 true 1318 4900 sidedPowerAbove = true := by decide +kernel
    exact iff_of_true ((span_iff _ (by decide) (by decide) hc h ht).mpr rfl) h
  · have hc : validSpan false 3 false 2 1317 sidedPowerBelow = true := by decide +kernel
    have hh := span_iff _ (by decide) (by decide) hc hs (by omega)
    exact iff_of_false (fun hl => Bool.false_ne_true (hh.mp hl)) h

theorem ordinary_crossover_factorial (hs : 2 ≤ s) (ht : s ≤ 8100) :
    crossoverWidth true s < (s - 1).factorial ↔ 252 ≤ s := by
  rcases lt_or_ge s 32 with hsmall | hmain
  · exact iff_of_false (fallback hs hsmall).1.not_gt (by omega)
  by_cases h : 252 ≤ s
  · have hc : validSpan true 0 true 252 8100 ordinaryFactorialAbove = true := by decide +kernel
    exact iff_of_true ((span_iff _ (by decide) (by decide) hc h ht).mpr rfl) h
  · have hc : validSpan true 0 false 32 251 ordinaryFactorialBelow = true := by decide +kernel
    have hh := span_iff _ (by decide) (by decide) hc hmain (by omega)
    exact iff_of_false (fun hl => Bool.false_ne_true (hh.mp hl)) h

/-- The first improvement over `9 ^ s` lasts eight integers, with two exceptions
before the final crossover. -/
theorem ordinary_crossover_power (hs : 2 ≤ s) (ht : s ≤ 8100) :
    crossoverWidth true s < 9 ^ s ↔ (4649 ≤ s ∧ s ≤ 4656) ∨ 4659 ≤ s := by
  rcases lt_or_ge s 32 with hsmall | hmain
  · exact iff_of_false (fallback hs hsmall).2.not_gt (by omega)
  rcases lt_or_ge s 4649 with hlo | hfirst
  · have hc : validSpan true 9 false 32 4648 ordinaryPowerBelow = true := by decide +kernel
    have hh := span_iff _ (by decide) (by decide) hc hmain (by omega)
    exact iff_of_false (fun hl => Bool.false_ne_true (hh.mp hl)) (by omega)
  rcases le_or_gt s 4656 with hisland | hnext
  · have hc : validSpan true 9 true 4649 4656 ordinaryPowerIsland = true := by decide +kernel
    have hh := span_iff _ (by decide) (by decide) hc hfirst hisland
    exact iff_of_true (hh.mpr rfl) (.inl ⟨hfirst, hisland⟩)
  rcases lt_or_ge s 4659 with hgap | hfinal
  · have hc : validSpan true 9 false 4657 4658 ordinaryPowerGap = true := by decide +kernel
    have hh := span_iff _ (by decide) (by decide) hc (s := s) (by omega) (by omega)
    exact iff_of_false (fun hl => Bool.false_ne_true (hh.mp hl)) (by omega)
  · have hc : validSpan true 9 true 4659 8100 ordinaryPowerAbove = true := by decide +kernel
    exact iff_of_true ((span_iff _ (by decide) (by decide) hc hfinal ht).mpr rfl) (.inr hfinal)

end Thresholds

