import Thresholds.FlagCount
import Thresholds.Counting
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness

/-! Spaces and events for the independent-evaluation lemma. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Clean
open Module

abbrev Functions (K A : Type*) [Field K] := Submodule K (A → K)
abbrev Point (K : Type*) (L B : ℕ) := (Fin L → K) × (Fin B → K)

variable {K A Ω ι : Type*} [Field K] {l L B : ℕ}

def pull (K : Type*) [Field K] (t : Fin l → A) : (A → K) →ₐ[K] (Fin l → K) where
  toFun f := f ∘ t
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def rows (H : Functions K A) (t : Fin l → A) : Flag.Space K l :=
  H.map (pull K t).toLinearMap

def functional (H : Functions K A) (x : A) : Dual K H :=
  (LinearMap.proj x).comp H.subtype

def Independent (H : Functions K A) (s : ℕ) (Y : Set A) : Prop :=
  ∀ n : ℕ, n ≤ s → ∀ t : Fin n → A, Function.Injective t →
    (∀ i, t i ∈ Y) → LinearIndependent K (fun i => functional H (t i))

def coeffs (K : Type*) [Field K] (l : ℕ) : Set (Fin l → K) :=
  {a | (∀ i, a i ≠ 0) ∧ ∀ i, i.val = 0 → a i = 1}

/-- A tuple with one relation of full support and rank at least its length minus one. -/
def Circuit (H : Functions K A) (a : Fin l → K) (t : Fin l → A) : Prop :=
  Function.Injective t ∧ a ∈ coeffs K l ∧ l ≤ finrank K (rows H t) + 1 ∧
    ∀ r ∈ rows H t, ∑ i, a i * r i = 0

def first (K : Type*) [Field K] (L B : ℕ) : Functions K (Point K L B) :=
  Submodule.span K (insert (1 : Point K L B → K) (Set.range fun i : Fin L =>
    fun x : Point K L B => x.1 i))

def allRows (K : Type*) [Field K] (L B : ℕ) : Functions K (Point K L B) :=
  first K L B ⊔ Submodule.span K (Set.range fun i : Fin B => fun x : Point K L B => x.2 i)

structure Spaces (H C : Functions K (Point K L B)) : Prop where
  quad : allRows K L B * allRows K L B ≤ H
  cube : first K L B * first K L B * first K L B ≤ H
  mixed : first K L B * allRows K L B ≤ C

def dims (t : Fin l → Point K L B) (a : Fin l → K) : ℕ × ℕ × ℕ :=
  let U := rows (first K L B) t
  let V := rows (allRows K L B) t
  (finrank K U, finrank K V, finrank K (Flag.orth a (U * V)))

def holds (X : Ω → Set A) (t : Fin l → A) : Set Ω := {ω | ∀ i, t i ∈ X ω}

def prob (s : Set Ω) : ℝ := (s.ncard : ℝ) / Nat.card Ω

def count (X : Ω → Set A) (ω : Ω) : ℝ := (X ω).ncard

/-- A finite uniform draw of independent equations with specified function spaces. -/
abbrev Draw (E : ι → Functions K A) := ∀ i, ↥(E i)

def locus (E : ι → Functions K A) (f : Draw E) : Set A :=
  {x | ∀ i, (f i).val x = 0}

def cleanEvent (H : Functions K A) (s : ℕ) (M r : ℝ) (X : Ω → Set A) : Set Ω :=
  {ω | ∃ Y ⊆ X ω, |(Y.ncard : ℝ) - M| ≤ 2 * M / r ∧ Independent H s Y}

end Thresholds.Clean
end

