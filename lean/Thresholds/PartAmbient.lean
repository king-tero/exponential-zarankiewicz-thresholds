import Thresholds.PartTensor
import Thresholds.ColourAmbient

/-! A union over all eligible placements in the ambient space. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Partite
open Module Thresholds.Clean Thresholds.Geo

variable {A K H X : Type*} [Field K] [Fintype K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H] [Fintype H] [Finite A] [Nonempty A] {d b J L S : ℕ}

def cost (d S b : ℕ) := b*d*S + S + 1

private theorem shifted (v : X → Dual K H) (one : H) (hone : ∀ x, v x one = 1)
    {p : Fin d} {E : Fin S → Fin d → X}
    (hi : distinct p E) (hs : short p E J)
    (h : ∃ U : Set X, (∀ i a, a ≠ p → E i a ∈ U) ∧ Colour.strong K v J U)
    (γ : Fin S → K) :
    ∃ Φ : Ink K H d → Fin S → H,
      (∀ G i x, v x (Φ G i) = paint v G (Function.update (E i) p x) - γ i) ∧
      ∀ B : Set (Fin S → H), prob (Φ ⁻¹' B) ≤ 1 * prob B := by
  obtain ⟨U,hU,hu⟩ := h
  obtain ⟨f,hf,he⟩ := tensor hi hs hU hu
  let c := fun i => γ i • one
  refine ⟨fun G => f G - c, ?_, ?_⟩
  · intro G i x
    simp only [Pi.sub_apply, c, map_sub, map_smul, hone, smul_eq_mul, mul_one, he]
  intro B
  have h : finrank K ((Fin S → H) ⧸ f.range) ≤ 0 := by
    rw [Submodule.finrank_quotient, LinearMap.range_eq_top.mpr hf, finrank_top, Nat.sub_self]
  have hp := Colour.prob_shifted f c B h
  rw [pow_zero] at hp
  exact hp

theorem ambient [Finite X] {r : ℝ} (hdq : d ≤ Fintype.card K) (hb : Nat.card X ≤ Fintype.card K ^ b)
    (v : X → Dual K H) (one : H) (hone : ∀ x, v x one = 1)
    (Y : A → Set X) (hr : 0 ≤ r)
    (h : prob {z : A × (Fin S → H) | L < {x | x ∈ Y z.1 ∧ ∀ i, v x (z.2 i) = 0}.ncard} ≤ r) :
    prob {z : A × Ink K H d | ∃ U : Set X, U ⊆ Y z.1 ∧ Colour.strong K v J U ∧
      ¬ fits (paint v z.2) U S J L} ≤ (Fintype.card K : ℝ) ^ cost d S b * r := by
  classical
  let F := {z : Fin d × (Fin S → Fin d → X) | distinct z.1 z.2 ∧ short z.1 z.2 J ∧
    ∃ U : Set X, (∀ i a, a ≠ z.1 → z.2 i a ∈ U) ∧ Colour.strong K v J U}
  have hcard : Nat.card (F × (Fin S → K)) ≤ Fintype.card K ^ cost d S b := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := K)]
    have hl : Nat.card F ≤ Nat.card (Fin d × (Fin S → Fin d → X)) :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    refine (Nat.mul_le_mul_right _ hl).trans ?_
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
      cost, pow_succ, pow_add, pow_mul, pow_mul]
    rw [mul_comm _ (Fintype.card K), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hdq (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _))
  choose Φ heval hprob using fun t : F × (Fin S → K) =>
    shifted v one hone t.1.property.1 t.1.property.2.1 t.1.property.2.2 t.2
  let C := {z : A × (Fin S → H) | L < {x | x ∈ Y z.1 ∧ ∀ i, v x (z.2 i) = 0}.ncard}
  let T (t : F × (Fin S → K)) := {z : A × Ink K H d | (z.1, Φ t z.2) ∈ C}
  have hT (t : F × (Fin S → K)) : prob (T t) ≤ r :=
    (Colour.prod_prob _ (hprob t) C).trans (by rwa [one_mul])
  refine (prob_many _ T ?_ hT).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hr)
  rintro z ⟨U,hUY,hu,hbad⟩
  unfold fits at hbad
  push Not at hbad
  obtain ⟨p,E,hi,hs,he,γ,hg⟩ := hbad
  let a : F × (Fin S → K) := (⟨(p,E), hi,hs,U,he,hu⟩,γ)
  refine ⟨a,?_⟩
  change L < {x | x ∈ Y z.1 ∧ ∀ i, v x (Φ a z.2 i) = 0}.ncard
  refine hg.trans_le (Set.ncard_le_ncard ?_)
  rintro x ⟨hx,hγ⟩
  exact ⟨hUY hx,fun i => (heval a z.2 i x).trans (sub_eq_zero.mpr (hγ i))⟩

end Thresholds.Partite

