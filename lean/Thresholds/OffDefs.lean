import Thresholds.AppClique
import Thresholds.Choices
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Colourings, independent sets and the sixteenth moment. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Off

open Thresholds.Clean

variable {X K Ω : Type*} {m : ℕ}

def independent (G : SimpleGraph X) (f : Fin m ↪ X) : Prop :=
  ∀ i j, ¬ G.Adj (f i) (f j)

def countIndependent (G : SimpleGraph X) (m : ℕ) : ℕ :=
  {f : Fin m ↪ X | independent G f}.ncard

def dense (G : SimpleGraph X) (q R : ℕ) : Prop :=
  ∀ U : Finset X, R ≤ U.card →
    ∃ x ∈ U, U.card ≤ 4*q * ((U:Set X) ∩ G.neighborSet x).ncard

def witness (k n s t N : ℕ) : Prop :=
  ∃ G : Fin k → SimpleGraph (Fin N),
    (∀ i, (completeBipartiteGraph (Fin s) (Fin t)).Free (G i)) ∧
    ∀ f : Fin n ↪ Fin N, ¬ ∀ i, independent (G i) f

def average [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω

def uniformPairs [Fintype K] (χ : Ω → Finset X → K) : Prop :=
  ∀ E : Finset (Finset X), E.card ≤ 16 → (∀ e ∈ E, e.card = 2) →
    ∀ a : E → K, prob {ω | ∀ e : E, χ ω e.val = a e} = 1 / (Fintype.card K : ℝ)^E.card

variable [DecidableEq X]

def step (f : Fin 16 → X) (i : Fin 16) : Finset X := {f i, f (i+1)}

def support (f : Fin 16 → X) : Finset (Finset X) :=
  Finset.univ.image (step f)

def paired (f : Fin 16 → X) : Prop :=
  ∀ i, ∃ j, i ≠ j ∧ step f i = step f j

def weight (A : Matrix X X ℝ) (f : Fin 16 → X) : ℝ :=
  ∏ i, A (f i) (f (i+1))

def walkSum [Fintype X] (A : Matrix X X ℝ) : ℝ :=
  ∑ f : Fin 16 → X, weight A f

def centre [Fintype K] [Zero K] [DecidableEq K] (χ : Finset X → K) : Matrix X X ℝ :=
  Matrix.of fun x y => if x = y then 0 else
    (if χ {x,y} = 0 then 1 else 0) - 1 / (Fintype.card K:ℝ)

def deviation (G : SimpleGraph X) [DecidableRel G.Adj] (q : ℕ) : Matrix X X ℝ :=
  Matrix.of fun x y => if x = y then 0 else
    (if G.Adj x y then 1 else 0) - 1 / (q:ℝ)

end Thresholds.Off

