import Thresholds.AppGrouping
import Thresholds.AppPaint
import Thresholds.ColourTransfer

/-! Choose exactly n vertices before the random functional. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Module Thresholds.Colour Thresholds.Clean

variable {K X H : Type*} [Field K] [Fintype K] [Finite X] [DecidableEq X]
  [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  {S t d n v L : ℕ}

theorem sample_zero (Y : X → Dual K H) {U : Set X} (hn : n ≤ U.ncard)
    (J : Finset (Finset (Fin v))) (ht : L < t)
    {r : ℝ} (hr : r < 1) (hp : prob {G : Paint K H d |
      ¬ fits (paint Y G) U d S L} ≤ r) :
    ∃ F : Host n, avoids F d S t ∧
      (n.descFactorial v:ℝ)*((Fintype.card K:ℝ)^(-(J.card:ℝ))-r) ≤ (injections J F:ℝ) := by
  let : Fintype U := Fintype.ofFinite _
  obtain ⟨e⟩ : Nonempty (Fin n ↪ U) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hn)
  let a := e.trans (Function.Embedding.subtype (· ∈ U))
  obtain ⟨G,hg,hj⟩ := many_injections Y a J _ hr hp
  have hχ : fits (paint Y G) U d S L := not_not.mp hg
  have h := fits_embedding hχ a (fun i => (e i).property) le_rfl
  exact ⟨_,avoid_group h {0} (by simpa using ht),hj⟩

end Thresholds.App

