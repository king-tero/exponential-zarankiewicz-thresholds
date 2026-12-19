import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform bound on the number of subspaces, with no upper bound on
the ambient dimension in terms of the field size. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo

open Module

/-- Counting a subspace together with one of its ordered bases injects
into the set of all r-tuples of ambient vectors. -/
private theorem count_with_bases (K : Type*) [Field K] [Fintype K] (B r : ℕ) :
    {U : Submodule K (Fin B → K) | finrank K U = r}.ncard *
      (∏ i : Fin r, (Fintype.card K ^ r - Fintype.card K ^ i.val)) ≤
    (Fintype.card K ^ B) ^ r := by
  let S := {U : Submodule K (Fin B → K) | finrank K U = r}
  have : Finite (Submodule K (Fin B → K)) :=
    Finite.of_injective (fun U : Submodule K (Fin B → K) => (U : Set (Fin B → K)))
      SetLike.coe_injective
  let : Fintype S := Fintype.ofFinite _
  let T (U : S) := {v : Fin r → U.val // LinearIndependent K v}
  let f (z : Σ U : S, T U) (i : Fin r) := (z.2.val i).val
  have hspan (z : Σ U : S, T U) : Submodule.span K (Set.range (f z)) = z.1.val := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (z.2.val i).property
    · have hli : LinearIndependent K (f z) :=
        z.2.property.map' z.1.val.subtype z.1.val.ker_subtype
      rw [finrank_span_eq_card hli, Fintype.card_fin, z.1.property]
  have hf : Function.Injective f := by
    rintro ⟨U, v⟩ ⟨W, w⟩ h
    have he : U = W := by
      apply Subtype.ext
      change (Sigma.mk U v).1.val = (Sigma.mk W w).1.val
      rw [← hspan, ← hspan, h]
    subst W
    congr 1
    exact Subtype.ext (funext fun i => Subtype.ext (congrFun h i))
  have hsize (U : S) : Nat.card (T U) =
      ∏ i : Fin r, (Fintype.card K ^ r - Fintype.card K ^ i.val) := by
    have h := card_linearIndependent (K := K) (V := U.val) (k := r) (ge_of_eq U.property)
    rw [U.property] at h
    exact h
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
    Nat.card_eq_fintype_card] at hc
  simp_rw [hsize] at hc
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at hc
  exact hc

/-- At least half the ordered r-tuples in dimension r are bases for q ≥ 3.
The loss in the product is at most the geometric sum of the individual losses. -/
private theorem basis_lower {q : ℝ} (hq : 3 ≤ q) (r : ℕ) :
    (q ^ r) ^ r ≤ 2 * ∏ i ∈ Finset.range r, (q ^ r - q ^ i) := by
  have hq₁ : 1 ≤ q := by linarith
  have hq₀ : 0 < q := by linarith
  have hprod (n : ℕ) (hn : n ≤ r) :
      1 - ∑ i ∈ Finset.range n, q ^ i / q ^ r ≤
        ∏ i ∈ Finset.range n, (1 - q ^ i / q ^ r) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ht : 0 ≤ 1 - q ^ n / q ^ r := by
        rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
        exact pow_le_pow_right₀ hq₁ (by omega)
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      apply le_trans _ (mul_le_mul_of_nonneg_right (ih (by omega)) ht)
      have hnn : 0 ≤ (∑ i ∈ Finset.range n, q ^ i / q ^ r) * (q ^ n / q ^ r) :=
        mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      linarith only [hnn]
  have hsum : (∑ i ∈ Finset.range r, q ^ i / q ^ r) ≤ 1 / 2 := by
    rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hs : 0 ≤ ∑ i ∈ Finset.range r, q ^ i := Finset.sum_nonneg fun _ _ => by positivity
    linarith only [mul_nonneg hs (sub_nonneg.mpr hq), geom_sum_mul q r]
  have he : (∏ i ∈ Finset.range r, (1 - q ^ i / q ^ r)) * (q ^ r) ^ r =
      ∏ i ∈ Finset.range r, (q ^ r - q ^ i) := by
    rw [show (q ^ r) ^ r = ∏ _i ∈ Finset.range r, q ^ r by simp,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
  have hh : 1 / 2 ≤ ∏ i ∈ Finset.range r, (1 - q ^ i / q ^ r) := by
    linarith only [hsum, hprod r le_rfl]
  linarith only [he, mul_le_mul_of_nonneg_right hh (show 0 ≤ (q ^ r) ^ r by positivity)]

theorem subspace_count_two (K : Type*) [Field K] [Fintype K] (B r : ℕ)
    (hq : 3 ≤ Fintype.card K) :
    ({U : Submodule K (Fin B → K) | finrank K U = r}.ncard : ℝ) ≤
      2 * (Fintype.card K : ℝ) ^ (r * (B - r)) := by
  let q := (Fintype.card K : ℝ)
  let S := {U : Submodule K (Fin B → K) | finrank K U = r}
  have hq₃ : 3 ≤ q := by unfold q; exact_mod_cast hq
  have hq₀ : 0 < q := by linarith
  have hprod : ((∏ i : Fin r, (Fintype.card K ^ r - Fintype.card K ^ i.val) : ℕ) : ℝ) =
      ∏ i ∈ Finset.range r, (q ^ r - q ^ i) := by
    rw [Nat.cast_prod, ← Fin.prod_univ_eq_prod_range (fun i => q ^ r - q ^ i) r]
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos i.isLt.le),
      Nat.cast_pow, Nat.cast_pow]
  have hc : (S.ncard : ℝ) * (∏ i ∈ Finset.range r, (q ^ r - q ^ i)) ≤ (q ^ B) ^ r := by
    rw [← hprod]
    unfold q S
    exact_mod_cast count_with_bases K B r
  have hexp : B * r ≤ r * (B - r) + r * r := by
    rw [← Nat.mul_add, Nat.mul_comm B]
    exact Nat.mul_le_mul_left _ (by omega)
  apply (mul_le_mul_iff_left₀ (show 0 < (q ^ r) ^ r by positivity)).mp
  change (S.ncard : ℝ) * _ ≤ 2 * q ^ (r * (B - r)) * _
  calc
    _ ≤ S.ncard * (2 * ∏ i ∈ Finset.range r, (q ^ r - q ^ i)) :=
      mul_le_mul_of_nonneg_left (basis_lower hq₃ r) (Nat.cast_nonneg _)
    _ ≤ 2 * (q ^ B) ^ r := by linarith only [hc]
    _ ≤ _ := by
      rw [← pow_mul, mul_assoc, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ q) hexp) (by norm_num)

theorem subspace_count (K : Type*) [Field K] [Fintype K] (B r : ℕ) (hq : 5 ≤ Fintype.card K) :
    ({U : Submodule K (Fin B → K) | finrank K U = r}.ncard : ℝ) ≤
      4 * (Fintype.card K : ℝ) ^ (r * (B - r)) :=
  (subspace_count_two K B r (by omega)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end Thresholds.Geo
