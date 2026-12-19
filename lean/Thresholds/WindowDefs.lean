import Thresholds.KST
import Thresholds.MultiAsymptotic

/-! A rectangular relation and its labelled bicliques. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Window

variable {X Y : Type*}

def rows (A : X → Y → Prop) (y : Y) : ℕ := {x | A x y}.ncard
def cols (A : X → Y → Prop) (x : X) : ℕ := {y | A x y}.ncard

def sparse (A : X → Y → Prop) (s t : ℕ) : Prop :=
  ∀ f : Fin s ↪ X, {y | ∀ i, A (f i) y}.ncard ≤ t

def biclique (A : X → Y → Prop) {b a : ℕ} (f : Fin b ↪ X) (g : Fin a ↪ Y) : Prop :=
  ∀ i j, A (f i) (g j)

def count (A : X → Y → Prop) (b a : ℕ) : ℕ :=
  {p : (Fin b ↪ X) × (Fin a ↪ Y) | biclique A p.1 p.2}.ncard

def restrict (A : X → Y → Prop) (U : Set X) (V : Set Y) : U → V → Prop :=
  fun x y => A x.val y.val

def part (A : X → Y → Prop) (V : Set Y) : X → V → Prop := fun x y => A x y.val

def step (A : X → Y → Prop) (x : X) : {r : X // r ≠ x} → {y : Y // A x y} → Prop :=
  restrict A {r | r ≠ x} {y | A x y}

def common (A : X → Y → Prop) {a : ℕ} (g : Fin a ↪ Y) : Set X :=
  {x | ∀ i, A x (g i)}

end Thresholds.Window

