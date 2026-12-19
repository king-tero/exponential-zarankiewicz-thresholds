import Thresholds.WindowDefs

/-! Low and mixed tuples of columns. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Window

open scoped Classical

variable {X Y : Type*} {a : ℕ}

def low (A : X → Y → Prop) (V : Set Y) (g : Fin a ↪ Y) : ℕ :=
  if ∀ i, g i ∈ V then 0 else (common A g).ncard

def pure (A : X → Y → Prop) (V : Set Y) (s : ℕ) (g : Fin a ↪ Y) : ℕ :=
  if ∀ i, g i ∈ Vᶜ then min (common A g).ncard (s-1) else 0

def large (A : X → Y → Prop) (n : ℕ) (w L : ℝ) : Set X :=
  {x | 2*n*w < (cols A x:ℝ) ∧ (n:ℝ)/L < cols A x}

def high (A : X → Y → Prop) (n s : ℕ) (w L : ℝ) : Set Y :=
  {y | (n:ℝ)*w/L+s ≤ rows A y}

def cost [Fintype X] (A : X → Y → Prop) (a : ℕ) (U : Set X) (V : Set Y) : ℕ :=
  ∑ x ∈ U.toFinset, a * cols (part A V) x * (cols A x)^(a-1)

end Thresholds.Window

