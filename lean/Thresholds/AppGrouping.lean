import Thresholds.Applications
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Set.Card.Arithmetic

/-! Grouping colours for the finite extremal and Ramsey bounds of Corollary 4. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Thresholds.Colour

variable {K : Type*} {n d S L t h q k : ℕ}

/-- Each of the at most `|C|^S` colour patterns has at most `L` extensions. -/
theorem avoid_group [Fintype K] {χ : Finset (Fin n) → K} (hχ : fits χ Set.univ d S L)
    (C : Set K) (ht : C.ncard^S * L < t) : avoids (fun e => χ e ∈ C) d S t := by
  classical
  intro E hi he
  let X := fun γ : Fin S → C =>
    {x : Fin n | x ∈ Set.univ ∧ (∀ i, x ∉ E i) ∧ ∀ i, χ (insert x (E i)) = (γ i).val}
  have hX (γ : Fin S → C) : (X γ).ncard ≤ L :=
    hχ E hi he (fun _ => Set.subset_univ _) (fun i => (γ i).val)
  refine lt_of_le_of_lt ?_ ht
  refine (Set.ncard_le_ncard (t := ⋃ γ, X γ) ?_).trans ?_
  · rintro x ⟨hx, hc⟩
    exact Set.mem_iUnion.mpr ⟨fun i => ⟨χ (insert x (E i)), hc i⟩,
      Set.mem_univ _, hx, fun _ => rfl⟩
  · refine (Set.ncard_iUnion_le_of_fintype X).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Set.fintypeCard_eq_ncard, Nat.nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun γ _ => hX γ)

private theorem preimage_size {f : K → K} (hf : Function.Bijective f) (C : Set K) :
    (f ⁻¹' C).ncard = C.ncard :=
  Set.ncard_preimage_of_injective_subset_range hf.injective
    (by rw [hf.surjective.range_eq]; exact Set.subset_univ _)

/-- Average over cyclic shifts of one colour group. Each edge appears in
exactly `h` of the `q` shifts. -/
theorem large_group (hp : possible (Fin q) d S L n) (hq : 0 < q)
    (hh : h ≤ q) (ht : h^S * L < t) :
    ∃ H : Host n, avoids H d S t ∧ h * n.choose d ≤ q * edges H d := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨χ, hχ⟩ := hp
  obtain ⟨A, _, hA⟩ := Set.exists_subset_card_eq
    (by simpa using hh : h ≤ (Set.univ : Set (Fin q)).ncard)
  let C := fun a : Fin q => (fun b => b + a) ⁻¹' A
  let H := fun a : Fin q => fun e => χ e ∈ C a
  obtain ⟨a, _, hmax⟩ := Finset.univ.exists_max_image (fun a => edges (H a) d)
    Finset.univ_nonempty
  refine ⟨H a, avoid_group hχ (C a) ?_, ?_⟩
  · rw [show (C a).ncard = h from (preimage_size (AddGroup.addRight_bijective a) A).trans hA]
    exact ht
  let D := Finset.univ.powersetCard (α := Fin n) d
  let r := fun e a => χ e + a ∈ A
  have hD : D.card = n.choose d := by
    unfold D
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Nat.mul_comm h, ← hD, ← Fintype.card_fin q, ← Finset.card_univ]
  apply Finset.card_mul_le_card_mul r
  · intro e _
    rw [← Set.ncard_coe_finset, Finset.coe_bipartiteAbove]
    simp only [Finset.mem_univ, true_and]
    exact ((preimage_size (AddGroup.addLeft_bijective (χ e)) A).trans hA).ge
  · intro b hb
    apply le_trans _ (hmax b hb)
    rw [← Set.ncard_coe_finset, Finset.coe_bipartiteBelow]
    refine Set.ncard_le_ncard ?_
    rintro e ⟨he, hr⟩
    exact ⟨Finset.mem_powersetCard_univ.mp he, hr⟩

/-- Partition the original colours by quotient, with remainders distinguishing
the colours in any one block. -/
theorem ramsey_group (hp : possible (Fin q) d S L n) (hh : 0 < h)
    (hq : q ≤ h*k) (ht : h^S * L < t) : ramseyWitness k n d S t := by
  classical
  obtain ⟨χ, hχ⟩ := hp
  let b : Fin q → Fin k := fun i => ⟨i.val / h, (Nat.div_lt_iff_lt_mul hh).mpr
    (i.isLt.trans_le (hq.trans_eq (Nat.mul_comm h k)))⟩
  refine ⟨fun e => b (χ e), fun c => ?_⟩
  let C := {i | b i = c}
  let f : C → Fin h := fun i => ⟨i.val.val % h, Nat.mod_lt _ hh⟩
  have hi : Function.Injective f := by
    intro x y he
    have hdiv : x.val.val / h = y.val.val / h :=
      congrArg Fin.val ((show b x.val = c from x.property).trans y.property.symm)
    have hmod : x.val.val % h = y.val.val % h := congrArg Fin.val he
    apply Subtype.ext
    apply Fin.ext
    exact (Nat.mod_add_div _ h).symm.trans (by rw [hdiv, hmod, Nat.mod_add_div])
  have hc : C.ncard ≤ h := by
    simpa only [Set.fintypeCard_eq_ncard, Fintype.card_fin] using Fintype.card_le_of_injective f hi
  exact avoid_group hχ C ((Nat.mul_le_mul_right L (Nat.pow_le_pow_left hc S)).trans_lt ht)

end Thresholds.App
