import Thresholds.FlagDefs

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Flag

open Module

variable {K : Type*} [Field K] {l : ℕ} {a : Fin l → K}

private def pairing (a : Fin l → K) : (Fin l → K) →ₗ[K] Dual K (Fin l → K) :=
  LinearMap.mk₂ K (dot a)
    (by intros; simp [dot, mul_add, add_mul, Finset.sum_add_distrib])
    (by intros; simp [dot, Finset.mul_sum, mul_left_comm, mul_assoc])
    (by intros; simp [dot, mul_add, Finset.sum_add_distrib])
    (by intros; simp [dot, Finset.mul_sum, mul_left_comm, mul_assoc])

private theorem pairing_injective (ha : ∀ i, a i ≠ 0) : Function.Injective (pairing a) := by
  intro x y h
  funext i
  have he (z : Fin l → K) : pairing a z (Pi.single i 1) = a i * z i := by
    change dot a z (Pi.single i 1) = _
    simp [dot, Pi.single_apply]
  apply mul_left_cancel₀ (ha i)
  rw [← he, ← he, h]

theorem orth_dim (ha : ∀ i, a i ≠ 0) (W : Space K l) :
    finrank K (orth a W) + finrank K W = l := by
  let e := LinearEquiv.ofInjectiveOfFinrankEq (pairing a) (pairing_injective ha)
    Subspace.dual_finrank_eq.symm
  have he : (orth a W).map e.toLinearMap = W.dualAnnihilator := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (Submodule.mem_dualAnnihilator _).mpr (mem_orth.mp hx)
    · intro φ hφ
      obtain ⟨x, rfl⟩ := e.surjective φ
      exact ⟨x, mem_orth.mpr ((Submodule.mem_dualAnnihilator _).mp hφ), rfl⟩
  rw [← e.finrank_map_eq, he, add_comm, Subspace.finrank_add_finrank_dualAnnihilator_eq,
    finrank_pi, Fintype.card_fin]

theorem orth_anti (a : Fin l → K) {U V : Space K l} (h : U ≤ V) :
    orth a V ≤ orth a U :=
  fun _ hx => mem_orth.mpr fun y hy => (mem_orth.mp hx) y (h hy)

theorem flag_product {U V : Space K l} (hf : IsFlag a U V) : V ≤ U * V := by
  intro x hx
  simpa using Submodule.mul_mem_mul hf.1 hx

theorem product_orth (a : Fin l → K) (U V : Space K l) :
    U * orth a (U * V) ≤ orth a V := by
  apply Submodule.mul_le.mpr
  intro x hx z hz
  apply mem_orth.mpr
  intro y hy
  have h := (mem_orth.mp hz) (x * y) (Submodule.mul_mem_mul hx hy)
  simpa [dot, mul_assoc, mul_comm, mul_left_comm] using h

private theorem one_dim {W : Space K l} (h : (1 : Fin l → K) ∈ W) (hl : 0 < l) :
    1 ≤ finrank K W := by
  refine finrank_pos_iff_exists_ne_zero.mpr ⟨⟨1, h⟩, ?_⟩
  intro he
  exact one_ne_zero (congrFun (congrArg Subtype.val he) ⟨0, hl⟩)

theorem flag_dims (ha : ∀ i, a i ≠ 0) {U V : Space K l} (hf : IsFlag a U V) (hl : 0 < l) :
    1 ≤ finrank K U ∧ finrank K U ≤ finrank K V ∧ 2 * finrank K V ≤ l ∧
    1 ≤ finrank K (orth a (U * V)) ∧ finrank K (orth a (U * V)) + finrank K V ≤ l := by
  have hk : U * V ≤ LinearMap.ker (pairing a 1) := by
    apply Submodule.mul_le.mpr
    intro x hx y hy
    change dot a 1 (x * y) = 0
    simpa [dot, mul_assoc] using (mem_orth.mp (hf.2.2.1 (hf.2.1 hx))) y hy
  have hone : (1 : Fin l → K) ∈ orth a (U * V) :=
    mem_orth.mpr fun _ hx => hk hx
  have hdim := orth_dim ha V
  have hself := Submodule.finrank_mono hf.2.2.1
  have hprod := Submodule.finrank_mono (orth_anti a (flag_product hf))
  exact ⟨one_dim hf.1 hl, Submodule.finrank_mono hf.2.1, by omega, one_dim hone hl, by omega⟩

/-- A fixed subspace spanned by the first n members of a chosen basis of W. -/
def slice (W : Space K l) (n : ℕ) : Space K l :=
  (Submodule.span K (Set.range ((finBasis K W) ∘ Fin.castLE (min_le_right n (finrank K W))))).map
    W.subtype

theorem slice_le (W : Space K l) (n : ℕ) : slice W n ≤ W :=
  W.map_subtype_le _

theorem slice_dim (W : Space K l) (n : ℕ) : finrank K (slice W n) = min n (finrank K W) := by
  have hi := (finBasis K W).linearIndependent.comp _
    (Fin.castLE_injective (min_le_right n (finrank K W)))
  rw [slice, Submodule.finrank_map_subtype_eq, finrank_span_eq_card hi, Fintype.card_fin]

end Thresholds.Flag
end

