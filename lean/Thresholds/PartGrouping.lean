import Thresholds.PartDefs
import Thresholds.AppGrouping

/-! Grouping colours on transversal edges and counting their images in a host. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Partite

variable {d S J L k q h t n : ℕ}

theorem avoid_group {K : Type*} [Finite K] {χ : (Fin d → Fin k) → K}
    (hχ : fits χ Set.univ S J L) (C : Set K) (ht : C.ncard^S * L < t) :
    avoids (fun x => χ x ∈ C) S J t := by
  classical
  let : Fintype C := Fintype.ofFinite C
  intro p E hd hs
  let X := fun γ : Fin S → C =>
    {x : Fin k | x ∈ Set.univ ∧ ∀ i, χ (Function.update (E i) p x) = (γ i).val}
  have hX (γ : Fin S → C) : (X γ).ncard ≤ L :=
    hχ p E hd hs (fun _ _ _ => Set.mem_univ _) (fun i => (γ i).val)
  refine lt_of_le_of_lt ((Set.ncard_le_ncard (t := ⋃ γ, X γ) ?_).trans ?_) ht
  · intro x hx
    exact Set.mem_iUnion.mpr ⟨fun i => ⟨_, hx i⟩, Set.mem_univ _, fun _ => rfl⟩
  · refine (Set.ncard_iUnion_le_of_fintype X).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Set.fintypeCard_eq_ncard, Nat.nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun γ _ => hX γ)

/-- Each transversal belongs to exactly `h` cyclic shifts of the chosen group. -/
theorem large_group (hp : possible (Fin q) d S J L k) (hq : 0 < q)
    (hh : h ≤ q) (ht : h^S * L < t) :
    ∃ R : (Fin d → Fin k) → Prop, avoids R S J t ∧ h * k^d ≤ q * {x | R x}.ncard := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨χ, hχ⟩ := hp
  obtain ⟨A, _, hA⟩ := Set.exists_subset_card_eq
    (by simpa using hh : h ≤ (Set.univ : Set (Fin q)).ncard)
  have shift {f : Fin q → Fin q} (hf : Function.Bijective f) : (f ⁻¹' A).ncard = h :=
    (congrArg ENat.toNat (Set.encard_preimage_of_bijective hf A)).trans hA
  let C := fun a : Fin q => (fun b => b + a) ⁻¹' A
  let R := fun a : Fin q => fun x => χ x ∈ C a
  obtain ⟨a, _, hmax⟩ := Finset.univ.exists_max_image (fun a => {x | R a x}.ncard)
    Finset.univ_nonempty
  refine ⟨R a, avoid_group hχ (C a) ?_, ?_⟩
  · rw [show (C a).ncard = h from shift (AddGroup.addRight_bijective a)]
    exact ht
  have hcount : (Finset.univ : Finset (Fin d → Fin k)).card * h ≤
      (Finset.univ : Finset (Fin q)).card * {x | R a x}.ncard := by
    apply Finset.card_mul_le_card_mul (fun x b => χ x + b ∈ A)
    · intro x _
      rw [← Set.ncard_coe_finset, Finset.coe_bipartiteAbove]
      simp only [Finset.mem_univ, true_and]
      exact (shift (AddGroup.addLeft_bijective (χ x))).ge
    · intro b hb
      apply le_trans _ (hmax b hb)
      rw [← Set.ncard_coe_finset, Finset.coe_bipartiteBelow]
      simp only [Finset.mem_univ, true_and]
      exact le_rfl
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.mul_comm (k^d) h]
    using hcount

theorem uniform (e : Fin d × Fin k ↪ Fin n) (R : (Fin d → Fin k) → Prop) :
    ∀ f, imageHost e R f → f.card = d := by
  rintro _ ⟨x, _, rfl⟩
  have hi : Function.Injective (fun i => e (i, x i)) :=
    fun _ _ h => (Prod.mk.inj (e.injective h)).1
  rw [row, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

theorem image_edges (e : Fin d × Fin k ↪ Fin n) (R : (Fin d → Fin k) → Prop) :
    {x | R x}.ncard ≤ App.edges (imageHost e R) d := by
  have hi : Function.Injective (row e) := by
    intro x y hxy
    funext i
    have hm : e (i, x i) ∈ row e y := by
      rw [← hxy]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    obtain ⟨rfl, h⟩ := Prod.mk.inj (e.injective hj)
    exact h.symm
  refine Set.ncard_le_ncard_of_injOn (row e) ?_ hi.injOn (Set.toFinite _)
  intro x hx
  have hm : imageHost e R (row e x) := ⟨x, hx, rfl⟩
  exact ⟨uniform e R _ hm, hm⟩

end Thresholds.Partite
