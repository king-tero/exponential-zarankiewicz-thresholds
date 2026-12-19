import Thresholds.Intersection

/-! Prescribed patterns in a rectangular array and the one-colour problem. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Sided
open Thresholds.Geo Thresholds.Clean

variable {K V : Type*} {m n s : ℕ}

def controlsOn (F : Fin m → V → K) (W : Set (Fin s ↪ Fin m)) (L : ℕ) : Prop :=
  ∀ r ∈ W, ∀ a : Fin s → K, {y | ∀ i, F (r i) y = a i}.ncard ≤ L

def avoidsOn (A : Fin m → Fin n → Prop) (W : Set (Fin s ↪ Fin m)) (t : ℕ) : Prop :=
  ∀ r ∈ W, ∀ c : Fin t ↪ Fin n, ¬ ∀ i j, A (r i) (c j)

def controls (F : Fin m → V → K) (s L : ℕ) : Prop :=
  ∀ (r : Fin s ↪ Fin m) (a : Fin s → K),
    {y | ∀ i, F (r i) y = a i}.ncard ≤ L

def avoids (A : Fin m → Fin n → Prop) (s t : ℕ) : Prop :=
  ∀ (r : Fin s ↪ Fin m) (c : Fin t ↪ Fin n), ¬ ∀ i j, A (r i) (c j)

def ones (A : Fin m → Fin n → Prop) : ℕ :=
  ∑ i, {j | A i j}.ncard

variable [Field K] {w T : ℕ}

def columns (t : Terms K s 0 w T) : Set (Point K (0+w) s) :=
  {y | ∀ i, polyEval K (0+w) s (t i).val y = 0}

def bad (L : ℕ) (r : Fin s ↪ Fin m) (a : Fin s → K) :
    Set ((Fin m → MainEq K s 0 w) × Terms K s 0 w T) :=
  {z | L < {y | y ∈ columns z.2 ∧ ∀ i, polyEval K (0+w) s (z.1 (r i)).val y = a i}.ncard}

def targetT (s : ℕ) (a : ℝ) : ℕ := ⌈2 * a * (s : ℝ)^2⌉₊

end Thresholds.Sided

