import Thresholds.ColourSym
import Thresholds.Choices

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Colour

open Module Thresholds.Clean Thresholds.Geo

theorem prod_prob {A Y Z : Type*} [Finite A] [Finite Y] [Finite Z]
    (Φ : Y → Z) {M : ℝ} (hΦ : ∀ B : Set Z, prob (Φ ⁻¹' B) ≤ M * prob B)
    (C : Set (A × Z)) : prob {z : A × Y | (z.1, Φ z.2) ∈ C} ≤ M * prob C := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite Z
  rw [prob_slice (Equiv.prodComm Y A), prob_slice (Equiv.prodComm Z A) C,
    ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
  intro a _
  exact hΦ {z | (a, z) ∈ C}

/-- Enumerating the vertices of each edge embeds the valid lists into a single
space of arrays, with no dependence on the chosen vertex subset. -/
private theorem list_count {X : Type*} [Finite X] {d S q b : ℕ}
    (F : Set (Fin S → Finset X)) (hF : ∀ E ∈ F, ∀ i, (E i).card = d-1)
    (hb : Nat.card X ≤ q ^ b) : Nat.card F ≤ q ^ (b * (d-1) * S) := by
  let enc (E : F) (i : Fin S) : Fin (d-1) → X :=
    Subtype.val ∘ (Finset.equivFinOfCardEq (hF E E.property i)).symm
  have hrange (E : F) (i : Fin S) : Set.range (enc E i) = (E.val i : Set X) := by
    unfold enc
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_val]
  have hinj : Function.Injective enc := by
    intro E E' he
    apply Subtype.ext
    funext i
    apply Finset.coe_injective
    rw [← hrange, ← hrange, he]
  apply (Nat.card_le_card_of_injective _ hinj).trans
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _

private theorem edge_independent {X K H : Type*} [DecidableEq X] [Field K] [AddCommGroup H]
    [Module K H] {S : ℕ} {v : X → Dual K H} {U : Set X} {E : Fin S → Finset X}
    (hu : strong K v S U) (he : ∀ i, (E i : Set X) ⊆ U) : EdgeIndependent K v E := by
  intro F hf hs
  let e := F.equivFin.symm
  apply (linearIndependent_equiv e).mp
  apply hu F.card hs (fun i => (e i).val) (Subtype.val_injective.comp e.injective)
  intro i
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (hf (e i).property)
  exact he j hj

variable {A K X H : Type*} [Finite A] [Nonempty A] [Finite X] [DecidableEq X]
    [Field K] [Fintype K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    {S L d b : ℕ} {r : ℝ} {v : X → Dual K H}

/-- The union is over edge lists in the ambient space, even when the
independent subset of vertices is chosen after the random draw. -/
theorem ambient (hd : 1 ≤ d) (hq : d-1 ≤ Fintype.card K)
    (hb : Nat.card X ≤ Fintype.card K ^ b) (one : H) (hone : ∀ x, v x one = 1)
    (Y : A → Set X) (hr : 0 ≤ r)
    (h : prob {z : A × (Fin S → H) | L < {x | x ∈ Y z.1 ∧ ∀ i, v x (z.2 i) = 0}.ncard} ≤ r) :
    prob {z : A × Paint K H d | ∃ U : Set X, U ⊆ Y z.1 ∧ strong K v S U ∧
      ¬ fits (paint v z.2) U d S L} ≤ (Fintype.card K : ℝ) ^ (budget d S b) * r := by
  classical
  let : Finite (Paint K H d) := Module.finite_of_finite K
  let : Finite H := Module.finite_of_finite K
  let F := {E : Fin S → Finset X | Function.Injective E ∧
    (∀ i, (E i).card = d-1) ∧ EdgeIndependent K v E}
  have hcard : Nat.card (F × (Fin S → K)) ≤ Fintype.card K ^ (b * (d-1) * S + S) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := K), pow_add]
    exact Nat.mul_le_mul_right _ (list_count F (fun _ hE => hE.2.1) hb)
  choose Φ heval hprob using fun t : F × (Fin S → K) =>
    specialize hd t.1.property.1 t.1.property.2.1 hq t.1.property.2.2 one hone t.2
  let C := {z : A × (Fin S → H) | L < {x | x ∈ Y z.1 ∧ ∀ i, v x (z.2 i) = 0}.ncard}
  let T (t : F × (Fin S → K)) := {z : A × Paint K H d | (z.1, Φ t z.2) ∈ C}
  let q : ℝ := Fintype.card K
  have hT (t : F × (Fin S → K)) : prob (T t) ≤ q ^ ((d-1)*S^2) * r :=
    (prod_prob _ (hprob t) C).trans (mul_le_mul_of_nonneg_left h (by positivity))
  refine (prob_many _ T ?_ hT).trans ?_
  · rintro z ⟨U, hUY, hu, hbad⟩
    unfold fits at hbad
    push Not at hbad
    obtain ⟨E, hinj, hsize, hsub, γ, hl⟩ := hbad
    let t : F × (Fin S → K) := (⟨E, hinj, hsize, edge_independent hu hsub⟩, γ)
    refine ⟨t, ?_⟩
    change L < {x | x ∈ Y z.1 ∧ ∀ i, v x (Φ t z.2 i) = 0}.ncard
    refine hl.trans_le (Set.ncard_le_ncard ?_)
    rintro x ⟨hx, hxe, hxγ⟩
    exact ⟨hUY hx, fun i => (heval t z.2 i x (hxe i)).trans (sub_eq_zero.mpr (hxγ i))⟩
  · rw [budget, pow_add, mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hcard

end Thresholds.Colour
end
