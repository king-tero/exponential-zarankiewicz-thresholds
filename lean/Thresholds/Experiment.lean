import Thresholds.CleanDefs

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Clean
open Module

variable {K A Ω : Type*} [Field K] {l L B D : ℕ}

def spaces (P : ℕ) (C : Functions K A) (G : Fin D → Functions K A) :
    Fin P ⊕ Fin D → Functions K A := Sum.elim (fun _ => C) G

abbrev outcome (P : ℕ) (C : Functions K A) (G : Fin D → Functions K A) :=
  Draw (spaces P C G)

def points (P : ℕ) (C : Functions K A) (G : Fin D → Functions K A) :
    outcome P C G → Set A := locus (spaces P C G)

def stratum (H : Functions K (Point K L B)) (a : Fin l → K) (v : ℕ × ℕ × ℕ) :
    Set (Fin l → Point K L B) := {t | Circuit H a t ∧ dims t a = v}

def badTuples (H : Functions K A) (Y : Set A) (l : ℕ) : Set (Fin l → A) :=
  {t | (∃ a, Circuit H a t) ∧ ∀ i, t i ∈ Y}

def badCount (H : Functions K A) (s : ℕ) (X : Ω → Set A) (ω : Ω) : ℝ :=
  ∑ l ∈ Finset.Icc 4 s, ((badTuples H (X ω) l).ncard : ℝ)

def avg [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω

end Thresholds.Clean
end

