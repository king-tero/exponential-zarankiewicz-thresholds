import Thresholds.CutWidth

/-! Leading forms when the terminal variables are treated as coefficients. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo
open MvPolynomial Thresholds.Clean

abbrev Block (R B : ℕ) := Fin R ⊕ Fin B

def baseWt (R B : ℕ) : Block R B → ℕ := Sum.elim (fun _ => 2) (fun _ => 3)

def fibreWt (R w B : ℕ) : Block (R + w) B → ℕ :=
  Sum.elim (Fin.append (fun _ : Fin R => 2) (fun _ : Fin w => 0)) (fun _ => 3)

def embed (R w B : ℕ) : Block R B → Block (R+w) B :=
  Sum.map (Fin.castAdd w) id

def terminal (R w B : ℕ) (i : Fin w) : Block (R+w) B := .inl (Fin.natAdd R i)

variable {K : Type*} [Field K] {B R w : ℕ}

def dropE (K : Type*) [Field K] (R w B : ℕ) :
    Poly K (R+w) B →ₐ[K] Poly K R B :=
  aeval (Sum.elim (Fin.append (fun i : Fin R => X (.inl i)) (fun _ => 0))
    (fun i => X (.inr i)))

def lead (K : Type*) [Field K] (R w B d : ℕ) :
    Poly K (R+w) B →ₗ[K] Poly K R B :=
  (dropE K R w B).toLinearMap.comp (weightedHomogeneousComponent (fibreWt R w B) d)

theorem fibre_embed (i : Block R B) : fibreWt R w B (embed R w B i) = baseWt R B i := by
  rcases i with i | i <;> simp [fibreWt, baseWt, embed]

theorem fibre_terminal (i : Fin w) : fibreWt R w B (terminal R w B i) = 0 := by
  simp [fibreWt, terminal]

theorem dropE_embed (i : Block R B) :
    dropE K R w B (X (embed R w B i)) = X i := by
  rcases i with i | i <;> simp [dropE, embed]

theorem dropE_terminal (i : Fin w) :
    dropE K R w B (X (terminal R w B i)) = 0 := by
  simp [dropE, terminal]

end Thresholds.Geo

