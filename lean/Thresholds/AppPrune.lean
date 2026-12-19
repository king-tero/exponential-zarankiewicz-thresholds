import Thresholds.AppGrouping

/-! Pruning a palette while retaining patterns that use at most a fixed number of colours. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App

variable {X K : Type*} [Fintype X] [Fintype K] {h e : ℕ}

/-- Each surviving pattern survives all but at most e of the possible deletions. -/
private theorem drop_colour (A : X → Set K) (hs : ∀ x, (A x).ncard ≤ e)
    (C : Set K) (hc : C.Nonempty) :
    ∃ c ∈ C, {x | A x ⊆ C}.ncard * (C.ncard - e) ≤
      C.ncard * {x | A x ⊆ C \ {c}}.ncard := by
  classical
  obtain ⟨c, hmem, hmax⟩ := C.toFinset.exists_max_image
    (fun j => {x | A x ⊆ C \ {j}}.ncard) (C.toFinset_nonempty.mpr hc)
  refine ⟨c, Set.mem_toFinset.mp hmem, ?_⟩
  rw [Set.ncard_eq_toFinset_card' {x | A x ⊆ C}, Set.ncard_eq_toFinset_card' C]
  apply Finset.card_mul_le_card_mul (fun x j => j ∉ A x)
  · intro x _
    rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_coe_finset,
      Finset.coe_bipartiteAbove]
    simp only [Set.mem_toFinset]
    exact (Nat.sub_le_sub_left (hs x) _).trans (Set.le_ncard_sdiff (A x) C)
  · intro j hj
    apply le_trans _ (hmax j hj)
    rw [← Set.ncard_coe_finset, Finset.coe_bipartiteBelow]
    simp only [Set.mem_toFinset]
    refine Set.ncard_le_ncard ?_
    rintro x ⟨hx,hj'⟩ y hy
    exact ⟨hx hy, fun hyj => hj' ((Set.mem_singleton_iff.mp hyj) ▸ hy)⟩

theorem prune (A : X → Set K) (hs : ∀ x, (A x).ncard ≤ e)
    (he : e ≤ h) (hh : h ≤ Fintype.card K) :
    ∃ C : Set K, C.ncard = h ∧ Fintype.card X * h.descFactorial e ≤
      {x | A x ⊆ C}.ncard * (Fintype.card K).descFactorial e := by
  induction hh using Nat.decreasingInduction with
  | self =>
    refine ⟨Set.univ, by simp, ?_⟩
    simp
  | of_succ m _ ih =>
    obtain ⟨C, hc, hC⟩ := ih (Nat.le_succ_of_le he)
    obtain ⟨c, hm, hdel⟩ := drop_colour A hs C ((Set.ncard_pos (Set.toFinite C)).mp (by omega))
    rw [hc] at hdel
    refine ⟨C \ {c}, by rw [Set.ncard_sdiff_singleton_of_mem hm, hc, Nat.add_sub_cancel], ?_⟩
    apply Nat.le_of_mul_le_mul_right (c := m+1) _ (Nat.succ_pos m)
    calc
      _ = Fintype.card X * (m+1).descFactorial e * (m+1-e) := by
        rw [mul_assoc _ ((m+1).descFactorial e), mul_comm ((m+1).descFactorial e), ← Nat.descFactorial_succ,
          Nat.succ_descFactorial_succ]
        ac_rfl
      _ ≤ {x | A x ⊆ C}.ncard * (Fintype.card K).descFactorial e * (m+1-e) :=
        Nat.mul_le_mul_right _ hC
      _ = {x | A x ⊆ C}.ncard * (m+1-e) * (Fintype.card K).descFactorial e := by ac_rfl
      _ ≤ (m+1) * {x | A x ⊆ C \ {c}}.ncard * (Fintype.card K).descFactorial e :=
        Nat.mul_le_mul_right _ hdel
      _ = _ := by ac_rfl

end Thresholds.App
