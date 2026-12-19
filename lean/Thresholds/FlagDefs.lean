import Thresholds.Compression
import Thresholds.Flags
import Thresholds.Circuit
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Flag

open Module

abbrev Space (K : Type*) [Field K] (l : ℕ) := Submodule K (Fin l → K)

variable {K : Type*} [Field K] {l : ℕ}

def dot (a x y : Fin l → K) : K := ∑ i, a i * x i * y i

def orth (a : Fin l → K) (W : Space K l) : Space K l where
  carrier := {x | ∀ y ∈ W, dot a x y = 0}
  zero_mem' := by intro y _; simp [dot]
  add_mem' := by
    intro x z hx hz y hy
    show dot a (x + z) y = 0
    have h : dot a (x + z) y = dot a x y + dot a z y := by
      simp [dot, mul_add, add_mul, Finset.sum_add_distrib]
    rw [h, hx y hy, hz y hy, zero_add]
  smul_mem' := by
    intro c x hx y hy
    show dot a (c • x) y = 0
    have h : dot a (c • x) y = c * dot a x y := by
      simp [dot, Finset.mul_sum, mul_left_comm, mul_assoc]
    rw [h, hx y hy, mul_zero]

theorem mem_orth {a x : Fin l → K} {W : Space K l} :
    x ∈ orth a W ↔ ∀ y ∈ W, dot a x y = 0 := Iff.rfl

def IsFlag (a : Fin l → K) (U V : Space K l) : Prop :=
  (1 : Fin l → K) ∈ U ∧ U ≤ V ∧ V ≤ orth a V ∧ U * U ≤ orth a U

def flags (a : Fin l → K) (k c δ : ℕ) : Set (Space K l × Space K l) :=
  {f | IsFlag a f.1 f.2 ∧ finrank K f.1 = k ∧ finrank K f.2 = c ∧
    finrank K (orth a (f.1 * f.2)) = δ}

def mainExponent (l k c δ : ℝ) : ℝ :=
  let D := l / 2
  let A := D - k
  let ε := D - c
  k * A + A ^ 2 / 2 + 3 * D * ε - max (δ - 3 * ε) 0 / (2 * D) * A * min k A

end Thresholds.Flag
end

