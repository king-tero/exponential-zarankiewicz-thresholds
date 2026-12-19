import Thresholds.AppBernoulli
import Thresholds.AppExtremal

/-! Common neighbours of a fixed list of sets in a random colouring. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Thresholds.Clean

variable {n d S t : ℕ} {K : Type*} [Fintype K] [Nonempty K]

/-- With x outside the base, the enlarged edge determines both x and the base edge. -/
theorem neighbour_tail (C : Set K) {δ : ℝ} (hd : 0 < δ)
    (E : Fin S → Finset (Fin n)) (hi : Function.Injective E) :
    prob {g : Finset (Fin n) → K |
      t ≤ {x : Fin n | (∀ i, x ∉ E i) ∧ ∀ i, g (insert x (E i)) ∈ C}.ncard} ≤
        (1 + δ * ((C.ncard : ℝ) / Fintype.card K)^S)^n / (1 + δ)^t := by
  classical
  let X := {x : Fin n // ∀ i, x ∉ E i}
  let f (z : X × Fin S) := insert z.1.val (E z.2)
  have hf : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    change insert x.val (E i) = insert y.val (E j) at he
    have hm : x.val ∈ insert y.val (E j) := he ▸ Finset.mem_insert_self _ _
    have hxy : x = y := Subtype.ext ((Finset.mem_insert.mp hm).resolve_right (x.property j))
    subst y
    have he' := congrArg (fun A : Finset (Fin n) => A.erase x.val) he
    simp only [Finset.erase_insert (x.property i), Finset.erase_insert (x.property j)] at he'
    exact Prod.ext rfl (hi he')
  have h := word_tail f hf C t hd
  rw [Fintype.card_fin] at h
  refine (Geo.prob_mono ?_).trans (h.trans ?_)
  · intro g hg
    let Y := {x : X | ∀ i, g (f (x,i)) ∈ C}
    change t ≤ Y.ncard
    rw [← Set.ncard_image_of_injective Y (Subtype.val_injective (p := fun x => ∀ i, x ∉ E i))]
    exact le_trans hg (Set.ncard_le_ncard (fun x hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩))
  · have hc : Fintype.card X ≤ n :=
      (Fintype.card_subtype_le (fun x : Fin n => ∀ i, x ∉ E i)).trans_eq (Fintype.card_fin n)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hc) (by positivity)

/-- Union bound over the ordered lists of distinct base edges. -/
theorem avoids_tail (C : Set K) (_hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    prob {g : Finset (Fin n) → K | ¬ avoids (fun e => g e ∈ C) d S t} ≤
      (n : ℝ)^((d-1)*S) * ((1 + δ * ((C.ncard : ℝ) / Fintype.card K)^S)^n / (1 + δ)^t) := by
  classical
  let W := Fin S ↪ {e : Finset (Fin n) // e.card = d-1}
  let E (w : W) (i : Fin S) := (w i).val
  let T (w : W) := {g : Finset (Fin n) → K |
    t ≤ {x : Fin n | (∀ i, x ∉ E w i) ∧ ∀ i, g (insert x (E w i)) ∈ C}.ncard}
  have hc : Nat.card W ≤ n^((d-1)*S) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_finset_len,
      Fintype.card_fin, Fintype.card_fin, pow_mul]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.choose_le_pow _ _) S)
  refine (Geo.prob_many _ T ?_ (fun w => neighbour_tail C hδ (E w)
    (Subtype.val_injective.comp w.injective))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  intro g hg
  change ¬ avoids _ _ _ _ at hg
  unfold avoids at hg
  push Not at hg
  obtain ⟨A,hi,ha,ht⟩ := hg
  exact ⟨⟨fun i => ⟨A i,ha i⟩, fun _ _ he => hi (congrArg Subtype.val he)⟩,ht⟩

end Thresholds.App
