import Thresholds.AppCone
import Thresholds.AppCliqueBounds

/-! Counting at the original width, with a larger range of edge counts. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Thresholds.Colour Filter

variable {d s S t v m : ℕ}

theorem four_squares (hd : 2 ≤ d) (hS : 2 ≤ S) (ht : level d S < t)
    (J : Finset (Finset (Fin v))) (hJ : ∀ e ∈ J, e.card = d)
    (he : J.card ≤ 4*S^2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ F : Host n, (∀ e, F e → e.card = d) ∧ avoids F d S t ∧
      (1/(automorphisms J:ℝ)-ε)*(n:ℝ)^((v:ℝ) - (J.card:ℝ)/S) ≤ (copies J F:ℝ) :=
  counting_lower hd hS ht J hJ (he.trans (budget_lower hd hS)) hε

theorem large_cliques (hs : 2 ≤ s) (ht : ordinaryWidth s < t)
    (hm : m ≤ 2*s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (completeBipartiteGraph (Fin s) (Fin t)).Free G ∧
      (1/(m.factorial:ℝ)-ε)*(n:ℝ)^(cliqueExponent m s) ≤ ((G.cliqueSet m).ncard:ℝ) :=
  clique_lower hs ht m ((Nat.choose_le_pow m 2).trans
    ((show m^2 ≤ 4*s^2 by nlinarith).trans (budget_lower (by decide) hs))) hε

theorem graph_budget_limit :
    Tendsto (fun s : ℕ => (edgeBudget 2 s : ℝ)/(s : ℝ)^2) atTop (nhds (143/16)) := by
  convert budget_limit (by decide : 2 ≤ 2) using 2
  norm_num

end Thresholds.App

