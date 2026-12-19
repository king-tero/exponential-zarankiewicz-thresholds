import Thresholds.Intersection
import Thresholds.Symmetric

/-! Common language for the three constructions in Section 6. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Colour

open Module Thresholds.Clean

variable {K X H : Type*} {d S L B w R : ℕ}

def fits [DecidableEq X] (χ : Finset X → K) (Y : Set X) (d S L : ℕ) : Prop :=
  ∀ (E : Fin S → Finset X), Function.Injective E → (∀ i, (E i).card = d-1) →
    (∀ i, ↑(E i) ⊆ Y) → ∀ γ : Fin S → K,
    {x | x ∈ Y ∧ (∀ i, x ∉ E i) ∧ ∀ i, χ (insert x (E i)) = γ i}.ncard ≤ L

def possible (K : Type*) (d S L n : ℕ) : Prop :=
  ∃ χ : Finset (Fin n) → K, fits χ Set.univ d S L

def strong (K : Type*) [Field K] [AddCommGroup H] [Module K H]
    (v : X → Dual K H) (S : ℕ) (Y : Set X) : Prop :=
  ∀ n : ℕ, n ≤ S → ∀ t : Fin n → X, Function.Injective t → (∀ i, t i ∈ Y) →
    LinearIndependent K (fun i => v (t i))

abbrev Paint (K H : Type*) [Field K] [AddCommGroup H] [Module K H] (d : ℕ) :=
  Dual K (symPiece K (Dual K H) d)

def evaluation (K : Type*) [Field K] (U : Submodule K (Poly K L B))
    (x : Point K L B) : Dual K U :=
  (LinearMap.proj x).comp ((polyEval K L B).toLinearMap.comp U.subtype)

def budget (d S b : ℕ) := b * (d-1) * S + S + (d-1) * S^2

def highProduct (d S : ℕ) : ℝ :=
  (2 : ℝ)^(2*S + lowerCuts S + extensionRows d S) *
    (3/2)^cubicRows S * (5/6)^lowerCuts S * degreeProduct (mainTarget d S) (extensionRows d S)

def level (d S : ℕ) : ℕ :=
  if 32 ≤ S ∧ extensionRows d S ≤ 4*S then ⌊highProduct d S⌋₊ else (4*d*S^2)^S

end Thresholds.Colour

