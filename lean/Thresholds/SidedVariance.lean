import Thresholds.SidedDefs
import Thresholds.CleanMoment
import Thresholds.CleanProb
import Thresholds.CleanRows
import Thresholds.PushDraw

/-! The common zeros of the terminal equations have the required size
except with probability at most the reciprocal of the field size. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Sided
open Thresholds.Geo Thresholds.Clean Module

private theorem lower_tail {Ω : Type*} [Fintype Ω] (X : Ω → ℝ) {q M : ℝ}
    (hq : 0 < q) (hM : q ^ 2 ≤ M) (hv : avg (fun ω => (X ω - M) ^ 2) ≤ M) :
    prob {ω | X ω < (1 - 1 / Real.sqrt q) * M} ≤ 1 / q := by
  classical
  let E := {ω | X ω < (1 - 1 / Real.sqrt q) * M}
  have hm : 0 < M := (sq_pos_of_pos hq).trans_le hM
  have hdev (ω : Ω) (hω : ω ∈ E) : q * M ≤ (X ω - M) ^ 2 := by
    have hx : M / Real.sqrt q ≤ M - X ω := by
      change X ω < (1 - 1 / Real.sqrt q) * M at hω
      rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul] at hω
      linarith only [hω]
    calc
      q * M ≤ M ^ 2 / q := (le_div_iff₀ hq).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right hM hm.le])
      _ = (M / Real.sqrt q) ^ 2 := by rw [div_pow, Real.sq_sqrt hq.le]
      _ ≤ (M - X ω) ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
      _ = _ := sub_sq_comm _ _
  have hsum : (E.ncard : ℝ) * (q * M) ≤ ∑ ω, (X ω - M) ^ 2 := by
    rw [Set.ncard_eq_toFinset_card', ← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum (fun ω hω => hdev ω (Set.mem_toFinset.mp hω))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E.toFinset)
        (fun _ _ _ => sq_nonneg _))
  apply (mul_le_mul_iff_left₀ (mul_pos hq hm)).mp
  rw [prob, Nat.card_eq_fintype_card, div_mul_eq_mul_div]
  apply (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)).trans
  exact hv.trans_eq (by field_simp)

variable {s : ℕ} (K : Type*) [Field K] [Fintype K] (w T : ℕ)

/-- The evaluation map may have a kernel. Its image on each equation
nevertheless has full rank at any two distinct points. -/
private theorem columns_prob (n : ℕ) (hn : n ≤ 2) (y : Fin n → Point K (0+w) s)
    (hy : Function.Injective y) :
    prob (holds (columns (T := T)) y) = ((Fintype.card K : ℝ) ^ (-(w : ℝ))) ^ n := by
  let φ := (polyEval K (0+w) s).toLinearMap
  let U := fun i : Fin w => polyT K (0+w) s (terminalDegree T (w-i.val))
  have hr (i : Fin w) : finrank K (rows ((U i).map φ) y) = n := by
    have hh := rows_three (poly_spaces K s (Fin.natAdd 0 : Fin w → Fin (0+w))) n
      (by omega) y hy
    have ht : rows ((U i).map φ) y = ⊤ := by
      apply top_unique
      rw [← hh]
      exact Submodule.map_mono (Submodule.map_mono
        (poly_le K s _ (terminalDegree_spec T (Nat.sub_pos_of_lt i.isLt)).1))
    rw [ht, finrank_top, finrank_pi, Fintype.card_fin]
  change prob (pushDraw φ U ⁻¹' holds (Clean.locus (fun i => (U i).map φ)) y) = _
  rw [push_prob, prob_locus]
  simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    neg_mul_eq_neg_mul, Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ Fintype.card K)]

theorem few_columns (hs : 2 ≤ s) :
    Clean.prob {t : Geo.Terms K s 0 w T | ((columns t).ncard : ℝ) <
      (1 - 1 / Real.sqrt (Fintype.card K)) * (Fintype.card K : ℝ)^s} ≤
      1 / (Fintype.card K : ℝ) := by
  let : Fintype (Geo.Terms K s 0 w T) := Fintype.ofFinite _
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast (Fintype.one_lt_card (α := K)).le
  refine lower_tail (count (columns (K := K) (s := s) (w := w) (T := T)))
    (by positivity) (pow_le_pow_right₀ hq hs) ?_
  refine (moments _ _ _ ?_ (by positivity) (columns_prob K w T)).2
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.zero_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Real.rpow_neg (by positivity), Real.rpow_natCast]
  field_simp

end Thresholds.Sided
