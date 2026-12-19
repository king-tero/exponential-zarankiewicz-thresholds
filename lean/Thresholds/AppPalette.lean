import Thresholds.AppPaint

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Module Thresholds.Clean

/-- A surjection realizes every palette tuple on a translate of the kernel.
For a proper image, the kernel alone suffices when the palette has at most q tuples. -/
theorem palette_lower {K V I : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype I] (F : V →ₗ[K] (I → K)) (C : Set K)
    (h0 : 0 ∈ C) (hq : C.ncard ^ Fintype.card I ≤ Fintype.card K) :
    (C.ncard : ℝ) ^ Fintype.card I * (Fintype.card K : ℝ) ^ (-(Fintype.card I : ℝ)) ≤
      prob {x | ∀ i, F x i ∈ C} := by
  let _ : Finite V := Module.finite_of_finite K
  let D := {x | ∀ i, F x i ∈ C}
  have hV : Nat.card V = Nat.card F.ker * Fintype.card K ^ finrank K F.range := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := V),
      Module.natCard_eq_pow_finrank (K := K) (V := F.ker),
      ← F.finrank_range_add_finrank_ker, pow_add, Nat.card_eq_fintype_card, mul_comm]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, prob,
    div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.card_pos (α := V))]
  suffices C.ncard ^ Fintype.card I * Nat.card V ≤ D.ncard * Fintype.card K ^ Fintype.card I by
    exact_mod_cast this
  rw [hV]
  by_cases hs : F.range = ⊤
  · rw [hs, finrank_top, finrank_pi, ← mul_assoc]
    apply Nat.mul_le_mul_right
    choose g hg using (fun y : I → C => LinearMap.range_eq_top.mp hs (fun i => (y i).val))
    have he (y : I → C) (z : F.ker) : F (g y + z.val) = fun i => (y i).val := by
      rw [map_add, LinearMap.mem_ker.mp z.property, add_zero, hg]
    let lift : (I → C) × F.ker → D := fun ⟨y, z⟩ =>
      ⟨g y + z.val, fun i => by rw [he]; exact (y i).property⟩
    have hinj : Function.Injective lift := by
      rintro ⟨y, z⟩ ⟨y', z'⟩ h
      have hv : g y + z.val = g y' + z'.val := congrArg Subtype.val h
      have hy : y = y' := by
        have hy' := congrArg F hv
        rw [he, he] at hy'
        exact funext fun i => Subtype.ext (congrFun hy' i)
      subst y'
      exact Prod.ext rfl (Subtype.ext (add_left_cancel hv))
    simpa only [Nat.card_prod, Nat.card_fun, Nat.card_coe_set_eq, Nat.card_eq_fintype_card
      (α := I)] using Nat.card_le_card_of_injective lift hinj
  · have hr := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hs)
    rw [finrank_top, finrank_pi] at hr
    have hk : Nat.card F.ker ≤ D.ncard := by
      change Nat.card ↥(F.ker : Set V) ≤ _
      rw [Nat.card_coe_set_eq]
      refine Set.ncard_le_ncard ?_ (Set.toFinite D)
      intro x hx i
      rw [LinearMap.mem_ker.mp hx]
      exact h0
    rw [mul_left_comm]
    refine Nat.mul_le_mul hk ((Nat.mul_le_mul_right _ hq).trans ?_)
    rw [← pow_succ']
    exact Nat.pow_le_pow_right Fintype.card_pos hr

end Thresholds.App
