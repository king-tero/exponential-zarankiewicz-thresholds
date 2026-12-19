import Thresholds.ColourFallback

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Filter Thresholds.Clean Thresholds.Colour

theorem fixed_fallback {d S E : ℕ} (hd : 2 ≤ d) (hS : 2 ≤ S)
    (hE : E + Colour.budget d S S + 2 ≤ 4*d*S^2) :
    ∀ᶠ q : ℕ in atTop, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq (Point K S 0)],
      Fintype.card K = q →
      let T := 4 * d * S ^ 2
      prob {G : Paint K (polyT K S 0 T) d |
        ¬ fits (paint (evaluation K (polyT K S 0 T)) G) Set.univ d S (T ^ S)} ≤
        (q : ℝ) ^ (-(E : ℝ) - 2) :=
  fallback_probability_of_budget hd hS hE

end Thresholds.App
