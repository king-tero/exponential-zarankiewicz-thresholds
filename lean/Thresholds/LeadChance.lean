import Thresholds.Experiment
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.GroupTheory.Coset.Basic

/-! Fixed-target probabilities for restrictions over an extension field. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo

open Module

variable {K L U V : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module L V] [Module K V] [IsScalarTower K L V]

/-- A finite generating set of the K-image also generates its L-span.
The ambient space V may be infinite dimensional. -/
theorem restriction_finite (F : U →ₗ[K] V) :
    FiniteDimensional L (Submodule.span L (Set.range F)) := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp F.finiteDimensional_range
  rw [← LinearMap.coe_range, ← hs, Submodule.span_span_of_tower]
  exact FiniteDimensional.span_of_finite L s.finite_toSet

theorem restriction_rank_le (F : U →ₗ[K] V) :
    Set.finrank L (Set.range F) ≤ finrank K F.range := by
  rw [Set.finrank, ← LinearMap.coe_range]
  exact Submodule.finrank_span_le_finrank F.range
    (Module.Finite.iff_fg.mp F.finiteDimensional_range)

variable [Fintype K]

/-- Every nonempty affine fibre has the size of the kernel. Its exact
probability over K is bounded above using the geometric rank over L. -/
theorem restriction_chance (F : U →ₗ[K] V) (z : V) :
    Clean.prob {x | F x = z} ≤ (Fintype.card K : ℝ) ^ (-(Set.finrank L (Set.range F) : ℝ)) := by
  have hf : {x | F x = z}.ncard ≤ Nat.card F.ker := by
    by_cases hz : z ∈ F.range
    · obtain ⟨u, rfl⟩ := hz
      rw [← Nat.card_coe_set_eq]
      exact (Nat.card_congr (F.toAddMonoidHom.fiberEquivKer u)).le
    · have he : {x | F x = z} = ∅ := by
        ext x
        exact iff_false_intro (fun h => hz ⟨x, h⟩)
      rw [he, Set.ncard_empty]
      exact Nat.zero_le _
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast (Fintype.one_lt_card (α := K)).le
  calc
    _ ≤ (Nat.card F.ker : ℝ) / Nat.card U :=
      div_le_div_of_nonneg_right (by exact_mod_cast hf) (Nat.cast_nonneg _)
    _ = (Fintype.card K : ℝ) ^ (-(finrank K F.range : ℝ)) := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := F.ker),
        Module.natCard_eq_pow_finrank (K := K) (V := U), Nat.card_eq_fintype_card,
        Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_sub (zero_lt_one.trans_le hq), ← F.finrank_range_add_finrank_ker, Nat.cast_add]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq
      (neg_le_neg (by exact_mod_cast restriction_rank_le (L := L) F))

theorem restriction_lower (F : U →ₗ[K] V) (z : V) {r : ℝ}
    (hr : r ≤ (Set.finrank L (Set.range F) : ℝ)) :
    Clean.prob {x | F x = z} ≤ (Fintype.card K : ℝ) ^ (-r) := by
  apply (restriction_chance (L := L) F z).trans
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (Fintype.one_lt_card (α := K)).le) (neg_le_neg hr)

end Thresholds.Geo
