import Thresholds.OffDefs

/-! Weighted independent sets on a finite vertex set. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Hard

open Classical

variable {X : Type*} (G : SimpleGraph X)

def stable (I : Finset X) : Prop := ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y

def family (U : Finset X) : Finset (Finset X) := U.powerset.filter (stable G)

theorem mem_family {I U : Finset X} : I ∈ family G U ↔ I ⊆ U ∧ stable G I := by
  simp [family]

def neigh (U : Finset X) (x : X) := U.filter (G.Adj x)

theorem mem_neigh {U : Finset X} {x y : X} :
    y ∈ neigh G U x ↔ y ∈ U ∧ G.Adj x y := Finset.mem_filter

def volume (U : Finset X) : ℝ := ∑ x ∈ U, ((neigh G U x).card : ℝ)

def free (W J : Finset X) : Finset X := W.filter (fun x => ∀ y ∈ J, ¬ G.Adj x y)

def Z (U : Finset X) (a : ℝ) : ℝ := ∑ I ∈ family G U, a^I.card

variable [DecidableEq X]

def load (U : Finset X) (a : ℝ) (x : X) : ℝ :=
  ∑ I ∈ family G U, if x ∈ I then a^I.card else 0

def total (U : Finset X) (a : ℝ) : ℝ := ∑ x ∈ U, load G U a x

end Thresholds.Hard

