import Thresholds.AppCone

/-! A transversal edge has one label in each of d ordered parts.
The missing coordinate in the lists is ignored. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Partite

open Thresholds.App

variable {X K : Type*} {d S n k : ℕ}

def distinct (p : Fin d) (E : Fin S → Fin d → X) : Prop :=
  ∀ i j, (∀ a, a ≠ p → E i a = E j a) → i = j

def short (p : Fin d) (E : Fin S → Fin d → X) (J : ℕ) : Prop :=
  ∀ a, a ≠ p → (Set.range (fun i => E i a)).ncard ≤ J

def fits (χ : (Fin d → X) → K) (Y : Set X) (S J L : ℕ) : Prop :=
  ∀ (p : Fin d) (E : Fin S → Fin d → X), distinct p E → short p E J →
    (∀ i a, a ≠ p → E i a ∈ Y) → ∀ γ : Fin S → K,
    {x | x ∈ Y ∧ ∀ i, χ (Function.update (E i) p x) = γ i}.ncard ≤ L

def possible (K : Type*) (d S J L k : ℕ) : Prop :=
  ∃ χ : (Fin d → Fin k) → K, fits χ Set.univ S J L

def avoids (R : (Fin d → X) → Prop) (S J t : ℕ) : Prop :=
  ∀ (p : Fin d) (E : Fin S → Fin d → X), distinct p E → short p E J →
    {x | ∀ i, R (Function.update (E i) p x)}.ncard < t

def bounded (F : Finset (Finset X)) (d J : ℕ) : Prop :=
  ∀ (p : Fin d) (α : X → Fin d),
    (∀ e ∈ F, ∀ i, i ≠ p ↔ ∃ x ∈ e, α x = i) →
    ∀ a, a ≠ p → {x | (∃ e ∈ F, x ∈ e) ∧ α x = a}.ncard ≤ J

def row (e : Fin d × Fin k ↪ Fin n) (x : Fin d → Fin k) : Finset (Fin n) :=
  Finset.univ.image (fun i => e (i,x i))

def imageHost (e : Fin d × Fin k ↪ Fin n) (R : (Fin d → Fin k) → Prop) : Host n :=
  fun A => ∃ x, R x ∧ row e x = A

end Thresholds.Partite

