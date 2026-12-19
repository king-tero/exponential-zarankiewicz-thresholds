import Thresholds.WindowSwap

/-! Bound incidences with a common row by marking one entry of the column tuple. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window

open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] {a : ℕ}

private theorem ncard_as_sum {Z : Type*} [Fintype Z] (p : Z → Prop) [DecidablePred p] :
    {z | p z}.ncard = ∑ z, if p z then 1 else 0 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Finset.sum_boole, Nat.cast_id]
  exact Fintype.card_subtype p

theorem part_sum (A : X → Y → Prop) (V : Set Y) :
    ∑ x, cols (part A V) x = ∑ y ∈ V.toFinset, rows A y := by
  rw [Finset.sum_subtype V.toFinset (fun _ => Set.mem_toFinset) (rows A)]
  simp only [cols, part, rows, ncard_as_sum]
  exact Finset.sum_comm

omit [Fintype X] in
private theorem marked_row (A : X → Y → Prop) (x : X) (V : Set Y) (k : ℕ) :
    {g : Fin (k+1) ↪ Y | (∃ i, g i ∈ V) ∧ x ∈ common A g}.ncard ≤
      (k+1) * cols (part A V) x * (cols A x)^k := by
  let S := {g : Fin (k+1) ↪ Y | (∃ i, g i ∈ V) ∧ x ∈ common A g}
  let M := {y : V | part A V x y}
  let C := {y | A x y}
  choose pos hpos using fun g : S => g.property.1
  let code (g : S) : (Fin (k+1) × M) × (Fin k → C) :=
    ((pos g, ⟨⟨g.val (pos g), hpos g⟩, g.property.2 (pos g)⟩),
      fun j => ⟨g.val ((pos g).succAbove j), g.property.2 _⟩)
  have hi : Function.Injective code := by
    intro f g h
    have he : pos f = pos g := congrArg (fun z => z.1.1) h
    refine Subtype.ext (Function.Embedding.ext fun i => ?_)
    by_cases hp : i = pos f
    · rw [hp]
      have hx : f.val (pos f) = g.val (pos g) := congrArg (fun z => z.1.2.val.val) h
      rwa [← he] at hx
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hp
    have hx : f.val ((pos f).succAbove j) = g.val ((pos g).succAbove j) :=
      congrArg (fun z => (z.2 j).val) h
    rwa [← he] at hx
  have h := Nat.card_le_card_of_injective code hi
  rw [Nat.card_coe_set_eq, Nat.card_prod, Nat.card_prod, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
  exact h

theorem marked_bound (ha : 1 ≤ a) (A : X → Y → Prop) (U : Set X) (V : Set Y) :
    ∑ g : Fin a ↪ Y, (if ∃ i, g i ∈ V then (common A g ∩ U).ncard else 0) ≤
      ∑ x ∈ U.toFinset, a * cols (part A V) x * (cols A x)^(a-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  let B (g : Fin (k+1) ↪ Y) (x : X) := (∃ i, g i ∈ V) ∧ x ∈ common A g
  have hc (g : Fin (k+1) ↪ Y) :
      (if ∃ i, g i ∈ V then (common A g ∩ U).ncard else 0) = cols (part B U) g := by
    by_cases h : ∃ i, g i ∈ V
    · rw [ite_eq_left h, cols]
      simp only [part, B, h, true_and]
      exact (Set.ncard_subtype (· ∈ U) (common A g)).symm
    · simp [h, cols, part, B]
  simp_rw [hc]
  rw [part_sum]
  exact Finset.sum_le_sum fun x _ => marked_row A x V k

end Thresholds.Window
