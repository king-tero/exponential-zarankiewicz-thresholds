import Thresholds.WindowDefs
import Thresholds.WindowSwap

/-! Labelled bicliques in the adjacency relation of a graph host. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window
variable {n : ℕ}

def adj (H : App.Host n) (x y : Fin n) : Prop := x ≠ y ∧ H {x,y}

/-- Every transversal of a one-part base is a singleton. The adjacency relation
excludes loops, so a common neighbour is automatically outside the first part. -/
theorem graph_count (H : App.Host n) (b a : ℕ) :
    Multi.count (Multi.box ![b] a) H = count (adj H) b a := by
  classical
  let u := fun _ : Fin 1 => b
  have hu : ![b] = u := by funext i; rw [Fin.eq_zero i]; rfl
  let e : (Σ i, Fin (u i)) ≃ Fin b :=
    { toFun := fun x => x.2
      invFun := fun i => ⟨0,i⟩
      left_inv := by rintro ⟨i,x⟩; obtain rfl := Fin.eq_zero i; rfl
      right_inv := fun _ => rfl }
  rw [hu, Multi.box, Multi.degree_count, count_rows,
    ← (e.embeddingCongr (Equiv.refl (Fin n))).sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  refine congrArg (fun z : Set (Fin n) => z.ncard.descFactorial a) ?_
  ext y
  change (y ∉ Set.range f ∧ ∀ E ∈ Partite.complete u, H (insert y (E.map f))) ↔
    ∀ i : Fin b, adj H (f ⟨0,i⟩) y
  constructor
  · rintro ⟨hy,h⟩ i
    refine ⟨fun he => hy ⟨⟨0,i⟩,he⟩, ?_⟩
    have hi := h _ (Partite.transversal_mem (u := u) (fun _ => i))
    rw [Partite.transversal, Finset.univ_unique, Finset.map_singleton, Finset.map_singleton,
      Finset.pair_comm] at hi
    exact hi
  · intro h
    constructor
    · rintro ⟨⟨i,x⟩,hx⟩
      obtain rfl := Fin.eq_zero i
      exact (h x).1 hx
    · intro E hE
      have hc := Partite.complete_uniform u E hE
      rw [Fintype.card_fin] at hc
      obtain ⟨⟨i,x⟩,rfl⟩ := Finset.card_eq_one.mp hc
      obtain rfl := Fin.eq_zero i
      rw [Finset.map_singleton, Finset.pair_comm]
      exact (h x).2

theorem graph_sparse {H : App.Host n} {s t : ℕ}
    (h : Multi.count (Multi.box ![s] t) H = 0) : sparse (adj H) s t := by
  classical
  rw [graph_count, count_rows, Finset.sum_eq_zero_iff] at h
  intro f
  exact (Nat.descFactorial_eq_zero_iff_lt.mp (h f (Finset.mem_univ f))).le

end Thresholds.Window
