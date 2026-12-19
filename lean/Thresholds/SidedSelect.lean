import Thresholds.SidedDefs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Set.Card.Arithmetic

/-! Select row-dependent sets of colours while avoiding the prescribed row tuples. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Sided

open Finset

variable {K V : Type*} [Fintype K] {m s t L : ℕ}

private theorem preimage_size {X Y : Type*} {f : X → Y} (hf : Function.Bijective f) (C : Set Y) :
    (f ⁻¹' C).ncard = C.ncard :=
  congrArg ENat.toNat (Set.encard_preimage_of_bijective hf C)

/-- Each entry lies in exactly `h` of the cyclic translates of a fixed group of colours. -/
private theorem popular [Nonempty K] {k h : ℕ} (f : Fin k → K) (hh : h ≤ Fintype.card K) :
    ∃ C : Set K, C.ncard = h ∧ h * k ≤ Fintype.card K * {j | f j ∈ C}.ncard := by
  classical
  let q := Fintype.card K
  let : NeZero q := ⟨Fintype.card_pos.ne'⟩
  let e := Fintype.equivFin K
  let P : Set (Fin q) := Set.range (Fin.castLE hh)
  have hP : P.ncard = h := (Set.ncard_range_of_injective (Fin.castLE_injective hh)).trans
    (Nat.card_fin h)
  let C := fun a : Fin q => (fun x => e x + a) ⁻¹' P
  obtain ⟨a, _, ha⟩ := univ.exists_max_image (fun a => {j | f j ∈ C a}.ncard) univ_nonempty
  refine ⟨C a, (preimage_size ((AddGroup.addRight_bijective a).comp e.bijective) P).trans hP, ?_⟩
  have hcount : (univ : Finset (Fin k)).card * h ≤
      (univ : Finset (Fin q)).card * {j | f j ∈ C a}.ncard := by
    apply card_mul_le_card_mul (fun j b => e (f j) + b ∈ P)
    · intro j _
      rw [← Set.ncard_coe_finset, coe_bipartiteAbove]
      simp only [mem_univ, true_and]
      exact ((preimage_size (AddGroup.addLeft_bijective (e (f j))) P).trans hP).ge
    · intro b hb
      apply le_trans _ (ha b hb)
      rw [← Set.ncard_coe_finset, coe_bipartiteBelow]
      simp only [mem_univ, true_and]
      exact le_rfl
  simpa only [card_univ, Fintype.card_fin, Nat.mul_comm k h] using hcount

variable [Finite V] {F : Fin m → V → K} {W : Set (Fin s ↪ Fin m)}

private theorem pattern_bound (hF : controlsOn F W L) (C : Fin m → Set K)
    (r : Fin s ↪ Fin m) (hr : r ∈ W) :
    {y | ∀ i, F (r i) y ∈ C (r i)}.ncard ≤ (∏ i, (C (r i)).ncard) * L := by
  classical
  let X := fun a : (i : Fin s) → ↥(C (r i)) => {y | ∀ i, F (r i) y = (a i).val}
  refine (Set.ncard_le_ncard (t := ⋃ a, X a) ?_).trans ?_
  · intro y hy
    exact Set.mem_iUnion.mpr ⟨fun i => ⟨_, hy i⟩, fun _ => rfl⟩
  · refine (Set.ncard_iUnion_le_of_fintype X).trans ?_
    have hX (a : (i : Fin s) → ↥(C (r i))) : (X a).ncard ≤ L :=
      hF r hr (fun i => (a i).val)
    simpa only [sum_const, card_univ, Fintype.card_pi, Set.fintypeCard_eq_ncard,
      Nat.nsmul_eq_mul] using sum_le_sum (s := univ) (fun a _ => hX a)

variable [Nonempty K]

theorem select_on (hs : 0 < s) (hF : controlsOn F W L)
    (h : Fin m → ℕ) (hh : ∀ i, h i ≤ Fintype.card K)
    (ht : ∀ r ∈ W, (∏ j, h (r j)) * L < t) (n : ℕ) :
    ∃ A : Fin m → Fin n → Prop, avoidsOn A W t ∧
      ∀ i, h i * min n (Nat.card V) ≤ Fintype.card K * {j | A i j}.ncard := by
  classical
  let : Fintype V := Fintype.ofFinite _
  let k := min n (Nat.card V)
  obtain ⟨e⟩ : Nonempty (Fin k ↪ V) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact min_le_right _ _)
  let b : Fin k ↪ Fin n := Fin.castLEEmb (min_le_left _ _)
  choose C hC hp using fun i => popular (fun j => F i (e j)) (hh i)
  let row := fun i => {j | F i (e j) ∈ C i}
  let A := fun i j => j ∈ b '' row i
  refine ⟨A, ?_, ?_⟩
  · intro r hr c hc
    have hex (j : Fin t) : ∃ z : Fin k, b z = c j := by
      obtain ⟨z, _, hz⟩ := hc ⟨0, hs⟩ j
      exact ⟨z, hz⟩
    choose z hz using hex
    have hi : Function.Injective z := fun j j' he =>
      c.injective ((hz j).symm.trans ((congrArg b he).trans (hz j')))
    have hsub : Set.range (e ∘ z) ⊆ {y | ∀ i, F (r i) y ∈ C (r i)} := by
      rintro _ ⟨j, rfl⟩ i
      obtain ⟨z', hz', he⟩ := hc i j
      have hzz := b.injective (he.trans (hz j).symm)
      subst z'
      exact hz'
    have hle := (Set.ncard_le_ncard hsub).trans (pattern_bound hF C r hr)
    simp only [Set.ncard_range_of_injective (e.injective.comp hi), Nat.card_fin, hC] at hle
    exact (ht r hr).not_ge hle
  · intro i
    change h i * k ≤ Fintype.card K * (b '' row i).ncard
    rw [Set.ncard_image_of_injective _ b.injective]
    exact hp i

theorem select_matrix (hs : 0 < s) (hF : controls F s L) (ht : L < t) (n : ℕ) :
    ∃ A : Fin m → Fin n → Prop, avoids A s t ∧
      m * min n (Nat.card V) ≤ Fintype.card K * ones A := by
  have hu : controlsOn F (Set.univ : Set (Fin s ↪ Fin m)) L := fun r _ => hF r
  obtain ⟨A, ha, hp⟩ := select_on hs hu (fun _ => 1) (fun _ => Fintype.card_pos)
    (fun _ _ => by simpa using ht) n
  refine ⟨A, fun r => ha r (Set.mem_univ _), ?_⟩
  simpa only [ones, mul_sum, one_mul, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
    using sum_le_sum (s := univ) (fun i _ => hp i)

end Thresholds.Sided
