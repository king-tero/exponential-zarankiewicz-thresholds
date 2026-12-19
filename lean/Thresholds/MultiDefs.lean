import Thresholds.PartComplete
import Thresholds.AppCopies

/-! Complete multipartite graphs on labelled vertices. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Multi
open Classical

variable {X : Type*} {n r : ℕ}

def extend (F : Finset (Finset X)) (b : ℕ) : Finset (Finset (X ⊕ Fin b)) :=
  F.biUnion (fun e => Finset.univ.image fun j : Fin b =>
    insert (Sum.inr j) (e.map Function.Embedding.inl))

theorem mem_extend {F : Finset (Finset X)} {b : ℕ} {D : Finset (X ⊕ Fin b)} :
    D ∈ extend F b ↔ ∃ e ∈ F, ∃ j : Fin b,
      insert (Sum.inr j) (e.map Function.Embedding.inl) = D := by
  simp only [extend,Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and]

def hit (F : Finset (Finset X)) (H : App.Host n) (f : X ↪ Fin n) : Prop :=
  ∀ e ∈ F, H (e.map f)

def count (F : Finset (Finset X)) (H : App.Host n) : ℕ :=
  {f : X ↪ Fin n | hit F H f}.ncard

def degree (F : Finset (Finset X)) (H : App.Host n) (f : X ↪ Fin n) : ℕ :=
  {x : Fin n | x ∉ Set.range f ∧ ∀ e ∈ F, H (insert x (e.map f))}.ncard

def link {b : ℕ} (H : App.Host n) (g : Fin b ↪ Fin n) : App.Host n :=
  fun e => ∀ j, g j ∉ e ∧ H (insert (g j) e)

def covers (F : Finset (Finset X)) : Prop := ∀ x, ∃ e ∈ F, x ∈ e

abbrev V (u : Fin r → ℕ) (a : ℕ) := (Σ i, Fin (u i)) ⊕ Fin a

def box (u : Fin r → ℕ) (a : ℕ) : Finset (Finset (V u a)) :=
  extend (Partite.complete u) a

def tail (u : Fin (r+1) → ℕ) (i : Fin r) := u i.succ

def volume (u : Fin r → ℕ) (a : ℕ) := (∑ i, u i) + a

def product (u : Fin r → ℕ) (a : ℕ) := (∏ i, u i) * a

def labelled [Finite X] (F : Finset (Finset X)) : Finset (Finset (Fin (Nat.card X))) :=
  F.map (Finset.mapEmbedding (Finite.equivFin X).toEmbedding).toEmbedding

end Thresholds.Multi

