import Thresholds.LeadYTrace
import Thresholds.LeadSubspaces
import Thresholds.ProbTools

/-! Union over rational annihilators of the projected components. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo

open Thresholds.Clean Module
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {B R w P N : ℕ}

theorem trace_uniform (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L]
    {u k j : ℕ} {c : Fin P → Aux K B R w}
    (hN : P + N = B + R) (hc : goodCone L N c) (U : Submodule K (Fin B → K))
    (hj : finrank K U + j = B) :
    prob (yLarge (N := N) L k u c U) ≤
      2 ^ (B + R) * 3 ^ ((B + R) ^ 2) * (Fintype.card K : ℝ) ^
        (-(((k + (B - P - j) : ℕ) : ℝ) * ((j : ℝ) * ((u : ℝ) + 1) / 2))) := by
  rcases le_or_gt (k + (B - P - j)) N with ht | ht
  · exact (y_trace L hN hc U hj).trans
      (trace_power (by positivity) (by omega) ht)
  · rw [y_trace_empty L hN hc U hj ht]
    simp only [prob, Set.ncard_empty, Nat.cast_zero, zero_div]
    positivity


def yCase (L : Type*) [Field L] [Algebra K L] (k u j : ℕ) (c : Fin P → Aux K B R w) :
    Set (Fin N → MainEq K B R w) :=
  {x | ∃ U : Submodule K (Fin B → K), finrank K U = B-j ∧ x ∈ yLarge L k u c U}

variable (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L] {c : Fin P → Aux K B R w}

theorem y_case_bound {u k j : ℕ} (hq : 5 ≤ Fintype.card K)
    (hN : P + N = B + R) (hc : goodCone L N c) (hj : j ≤ B) :
    prob (yCase (N := N) L k u j c) ≤
      4 * 2^(B+R) * 3^((B+R)^2) * (Fintype.card K : ℝ) ^
        ((j : ℝ) * ((B : ℝ) - j) - (↑(k + max 0 (B - P - j)) : ℝ) * j * ((u : ℝ) + 1) / 2) := by
  let : Finite (MainEq K B R w) := Module.finite_of_finite K
  let I := {U : Submodule K (Fin B → K) | finrank K U = B-j}
  let q := (Fintype.card K : ℝ)
  have hq' : 0 < q := by unfold q; positivity
  let e := ((k + (B-P-j) : ℕ) : ℝ) * ((j : ℝ) * ((u : ℝ)+1)/2)
  let cost := 2^(B+R) * 3^((B+R)^2) * q ^ (-e)
  have hcost : 0 ≤ cost := by unfold cost; positivity

  have hcard : (Fintype.card I : ℝ) ≤ 4 * q ^ ((j : ℝ) * ((B : ℝ) - j)) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hd := subspace_count K B (B-j) hq
    rw [Nat.sub_sub_self hj, Nat.mul_comm, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_sub hj] at hd
    exact hd
  calc
    _ ≤ ∑ U : I, prob (yLarge (N := N) L k u c U.val) := by
      apply prob_cover
      rintro x ⟨U, hU, hx⟩
      exact ⟨⟨U, hU⟩, hx⟩
    _ ≤ ∑ _ : I, cost := by
      apply Finset.sum_le_sum
      intro U _
      have hu : finrank K U.val = B-j := U.property
      exact trace_uniform L hN hc U.val (j := j) (by omega)
    _ ≤ (4 * q ^ ((j : ℝ) * ((B : ℝ) - j))) * cost := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hcost
    _ = _ := by
      rw [max_eq_right (Nat.zero_le _), sub_eq_add_neg
        ((j : ℝ) * ((B : ℝ) - j)), Real.rpow_add hq']
      have he : ((k + (B-P-j) : ℕ) : ℝ)*j*((u : ℝ)+1)/2 = e := by unfold e; ring
      rw [he]
      unfold cost q
      ring


theorem leading_failure {S T u k : ℕ} (hq : 5 ≤ Fintype.card K)
    (hN : P + N = B + R) (hc : goodCone L N c)
    (hS : 2 ≤ S) (hSB : S ≤ B-P) (hT : 2*(B+R)^2 ≤ T)
    (hu : u = ⌈√(6 * (T : ℝ) / S)⌉₊)
    (hk : k = if R = 0 then u else 2*u) :
    prob {x : Fin N → MainEq K B R w | ¬ smallCone L k c x} ≤
      (Fintype.card K : ℝ) ^ (-(2 * (T : ℝ))) := by
  let : Finite (MainEq K B R w) := Module.finite_of_finite K
  let I := Finset.Icc u B
  let Z := zLarge (N := N) L u c
  let Y := fun j => yCase (N := N) L k u j c
  let U := {x | ∃ j ∈ I, x ∈ Y j}
  have hsum : prob U ≤ ∑ j ∈ I, prob (Y j) := by
    rw [← Finset.sum_coe_sort]
    refine prob_cover U (fun j : I => Y j.val) ?_
    rintro x ⟨j, hj, hx⟩
    exact ⟨⟨j,hj⟩,hx⟩
  have hcov : {x : Fin N → MainEq K B R w | ¬ smallCone L k c x} ⊆ Z ∪ U := by
    intro x hx
    change ¬ smallCone L k c x at hx
    unfold smallCone at hx
    push Not at hx
    obtain ⟨p, hp, hdim⟩ := hx
    rcases lead_split (u := u) hp.1.1 (hk ▸ hdim) with hi | ⟨hne, hi⟩
    · let W := ann K (orbit K p Sum.inr)
      have h : u + finrank K W ≤ B := y_ann_le (K := K) hp.1.1 hi
      refine Or.inr ⟨B - finrank K W, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        W, by omega, p, hp, hdim, hi, rfl⟩
    · rw [ite_eq_right hne] at hk
      exact Or.inl ⟨p, hp, hk ▸ hdim, hi⟩
  refine (prob_split hcov).trans ((add_le_add le_rfl hsum).trans ?_)
  have huk : u ≤ k := by rw [hk]; split <;> omega
  exact leading_cut_failure (by exact_mod_cast hq) hS hSB (Nat.le_add_right _ _) hT hu huk
    (z_trace L hN hc) (fun j hj => y_case_bound L hq hN hc (Finset.mem_Icc.mp hj).2)

end Thresholds.Geo

