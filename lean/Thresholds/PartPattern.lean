import Thresholds.PartDefs
import Thresholds.MultiDefs

/-! A presentation of a d-partite pattern, with one vertex from each part on every edge. -/
set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Partite
variable {X : Type*} {d k : ℕ}

def presents (F : Finset (Finset X)) (π : X → Fin d) (w : F → Fin d → X) : Prop :=
  (∀ e j, π (w e j) = j) ∧ ∀ e, Set.range (w e) = (e.val : Set X)

def partite (F : Finset (Finset X)) (d : ℕ) : Prop :=
  ∃ (π : X → Fin d) (w : F → Fin d → X), presents F π w

noncomputable def occurrences {I : Type*} (w : I → Fin d → X) (R : (Fin d → Fin k) → Prop) : ℕ :=
  {f : X ↪ Fin k | ∀ i, R (f ∘ w i)}.ncard

end Thresholds.Partite

