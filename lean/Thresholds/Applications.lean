import Thresholds.ColourDefs

/-! Finite witnesses to the extremal and Ramsey inequalities. Only the values
on d-sets are used. The avoidance property is simultaneous over all bases. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.App

variable {n v : ℕ}

abbrev Host (n : ℕ) := Finset (Fin n) → Prop

def edges (H : Host n) (d : ℕ) : ℕ :=
  {e : Finset (Fin n) | e.card = d ∧ H e}.ncard

def avoids (H : Host n) (d S t : ℕ) : Prop :=
  ∀ E : Fin S → Finset (Fin n), Function.Injective E → (∀ i, (E i).card = d-1) →
    {x | (∀ i, x ∉ E i) ∧ ∀ i, H (insert x (E i))}.ncard < t

def ramseyWitness (k n d S t : ℕ) : Prop :=
  ∃ χ : Finset (Fin n) → Fin k, ∀ c : Fin k, avoids (fun e => χ e = c) d S t

def injections (J : Finset (Finset (Fin v))) (H : Host n) : ℕ :=
  {f : Fin v ↪ Fin n | ∀ e ∈ J, H (e.map f)}.ncard

def automorphisms (J : Finset (Finset (Fin v))) : ℕ :=
  {f : Equiv.Perm (Fin v) | ∀ e ∈ J, e.map f.toEmbedding ∈ J}.ncard

def copies (J : Finset (Finset (Fin v))) (H : Host n) : ℕ :=
  injections J H / automorphisms J

end Thresholds.App

