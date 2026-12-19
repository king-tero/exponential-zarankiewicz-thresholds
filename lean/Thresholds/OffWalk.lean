import Thresholds.OffDefs

/-! Support and counting bounds for closed walks of length sixteen. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Off

variable {X : Type*} [DecidableEq X]

theorem paired_card {f : Fin 16 → X} (h : paired f) : (support f).card ≤ 8 := by
  have hsum : (support f).card * 2 ≤ (Finset.univ : Finset (Fin 16)).card := by
    have hm : Set.MapsTo (step f) ↑(Finset.univ : Finset (Fin 16)) ↑(support f) :=
      fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [Finset.card_eq_sum_card_fiberwise hm, ← Nat.nsmul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, hij, heq⟩ := h i
    exact Finset.one_lt_card_iff.mpr ⟨i, j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩, hij⟩
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- Every first visit after the initial vertex uses a new unordered edge. -/
private theorem prefix_bound (x : ℕ → X) (k : ℕ) :
    ((Finset.range (k+1)).image x).card ≤
      ((Finset.range k).image (fun i => ({x i, x (i+1)} : Finset X))).card + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one (n := k+1), Finset.image_insert]
    conv_rhs => rw [Finset.range_add_one (n := k), Finset.image_insert]
    by_cases hv : x (k+1) ∈ (Finset.range (k+1)).image x
    · rw [Finset.insert_eq_of_mem hv]
      exact ih.trans (Nat.add_le_add_right (Finset.card_le_card (Finset.subset_insert _ _)) 1)
    have he : {x k, x (k+1)} ∉
        (Finset.range k).image (fun i => ({x i, x (i+1)} : Finset X)) := by
      intro h
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
      have hmem : x (k+1) ∈ ({x j, x (j+1)} : Finset X) := by rw [heq]; simp
      rw [Finset.mem_range] at hj
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      apply hv
      rcases hmem with h | h
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), h.symm⟩
      · exact Finset.mem_image.mpr ⟨j+1, Finset.mem_range.mpr (by omega), h.symm⟩
    rw [Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem he]
    exact Nat.succ_le_succ ih

open scoped Fin.NatCast in
theorem vertices_card (f : Fin 16 → X) :
    (Finset.univ.image f).card ≤ (support f).card + 1 := by
  let x := fun i : ℕ => f (i : Fin 16)
  refine (Finset.card_le_card ?_).trans ((prefix_bound x 15).trans
    (Nat.add_le_add_right (Finset.card_le_card ?_) 1))
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, by simp [x]⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨(i : Fin 16), Finset.mem_univ _, by simp [step, x]⟩

private theorem decode_cast {n k j : ℕ} (h : n ≤ k) (hj : n ≤ j+1) (a : Fin n) :
    Fin.ofNat (j+1) (Fin.castLE h a).val = Fin.castLE hj a :=
  Fin.ext (Nat.mod_eq_of_lt (a.isLt.trans_le hj))

/-- Encode each walk by sixteen labels and a list of at most `j+1` vertices.
Padding the list by the initial vertex needs no nonemptiness assumption on X. -/
theorem walk_count (X : Type*) [Fintype X] [DecidableEq X] (j : ℕ) :
    {f : Fin 16 → X | (support f).card = j}.ncard ≤ 16^16 * Fintype.card X^(j+1) := by
  let decode : ((Fin 16 → Fin 16) × (Fin (j+1) → X)) → Fin 16 → X :=
    fun p i => p.2 (Fin.ofNat (j+1) (p.1 i).val)
  have hcover : {f : Fin 16 → X | (support f).card = j} ⊆ decode '' Set.univ := by
    intro f hf
    let V := Finset.univ.image f
    have hv : V.card ≤ j+1 := (vertices_card f).trans_eq (congrArg (· + 1) hf)
    have h16 : V.card ≤ 16 := Finset.card_image_le.trans (by simp)
    let pos (i : Fin 16) := V.equivFin ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
    let labels := fun i => Fin.castLE h16 (pos i)
    let verts : Fin (j+1) → X := Function.extend (Fin.castLE hv)
      (fun a => (V.equivFin.symm a).val) (fun _ => f 0)
    refine ⟨(labels, verts), Set.mem_univ _, ?_⟩
    funext i
    have hc : Fin.ofNat (j+1) (labels i).val = Fin.castLE hv (pos i) :=
      decode_cast h16 hv (pos i)
    simp only [decode, hc, verts, (Fin.castLE_injective hv).extend_apply, pos,
      Equiv.symm_apply_apply]
  apply (Set.ncard_le_ncard hcover).trans
  refine (Set.ncard_image_le (Set.toFinite _)).trans_eq ?_
  rw [Set.ncard_univ, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
    Nat.card_eq_fintype_card]

end Thresholds.Off
