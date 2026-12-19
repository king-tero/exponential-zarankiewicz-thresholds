import Thresholds.SidedPattern
import Thresholds.SidedCost
import Thresholds.SidedVariance
import Thresholds.SidedSelect
import Thresholds.Choices

/-! Simultaneous pattern control and the density of the selected binary matrix. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Sided
open Thresholds.Clean Thresholds.Geo Real

variable {s m w T n t : ℕ} {K : Type*} [Field K] [Fintype K]

def anyBad (m L : ℕ) : Set ((Fin m → MainEq K s 0 w) × Terms K s 0 w T) :=
  {z | ∃ (r : Fin s ↪ Fin m) (a : Fin s → K), z ∈ bad L r a}

theorem pattern_union (hq : 2^40 ≤ Fintype.card K) (hs : 2 ≤ s) (hT : 2*s^2 ≤ T)
    (hw : w = extra s T 0)
    (hm : (m : ℝ)^s ≤ (Fintype.card K : ℝ)^((T : ℝ)/2)) :
    prob (anyBad (K := K) (s := s) (w := w) (T := T) m
      (2^(s+w) * degreeProduct T w)) ≤ 1/2 := by
  classical
  let ι := (Fin s ↪ Fin m) × (Fin s → K)
  have hi : Nat.card ι ≤ m^s * Fintype.card K ^ s := by
    have hle := Fintype.card_le_of_injective (fun r : Fin s ↪ Fin m => (r : Fin s → Fin m))
      (fun _ _ he => DFunLike.coe_injective he)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
    unfold ι
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hle
  refine (prob_many (anyBad (K := K) (s := s) (w := w) (T := T) m (2^(s+w) * degreeProduct T w))
    (fun p : ι => bad (w := w) (T := T) (2^(s+w) * degreeProduct T w) p.1 p.2)
    (fun _ ⟨r,a,h⟩ => ⟨(r,a),h⟩) (fun p => bad_bound (by omega) hs hT hw p.1 p.2)).trans ?_
  apply le_trans _ (pattern_cost_forty (m := m^s) hq hs hT hw (by simpa using hm))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by unfold Geo.failure; positivity)


/-- All row lists and all prescribed values are controlled on the same set of columns. -/
theorem sided_array (K : Type*) [Field K] [Fintype K] (hq : 2^40 ≤ Fintype.card K)
    (hs : 2 ≤ s) (hT : 2*s^2 ≤ T) (hw : w = extra s T 0)
    (hm : (m : ℝ)^s ≤ (Fintype.card K : ℝ)^((T : ℝ)/2)) :
    ∃ Y : Set (Point K (0+w) s),
      (1 - 1 / √(Fintype.card K)) * (Fintype.card K : ℝ)^s ≤ Y.ncard ∧
      ∃ F : Fin m → Y → K, controls F s (2^(s+w) * degreeProduct T w) := by
  let L := 2^(s+w) * degreeProduct T w
  let B := anyBad (K := K) (s := s) (w := w) (T := T) m L
  let C := {t : Terms K s 0 w T | ((columns t).ncard : ℝ) <
    (1 - 1 / √(Fintype.card K)) * (Fintype.card K : ℝ)^s}
  have h : prob (B ∪ Prod.snd ⁻¹' C) < 1 := by
    refine (prob_union _ _).trans_lt ?_
    rw [prob_snd]
    refine (add_le_add (pattern_union hq hs hT hw hm) (few_columns K w T hs)).trans_lt ?_
    have hq' : (2 : ℝ) < Fintype.card K := by exact_mod_cast (by omega : 2 < Fintype.card K)
    linarith [one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 2) hq']
  obtain ⟨⟨x,t⟩, hxt⟩ := exists_outside h
  refine ⟨columns t, le_of_not_gt (fun h => hxt (.inr h)),
    fun j y => polyEval K (0+w) s (x j).val y.val, ?_⟩
  intro r a
  have hnot : (x,t) ∉ bad L r a := fun hb => hxt (.inl ⟨r,a,hb⟩)
  unfold bad at hnot
  rw [Set.mem_ofPred_eq] at hnot
  refine le_trans ?_ (le_of_not_gt hnot)
  exact Set.ncard_le_ncard_of_injOn Subtype.val (fun y hy => ⟨y.property,hy⟩)
    Subtype.val_injective.injOn (Set.toFinite _)


theorem size_transfer {q a N E : ℕ} (hq : 1 ≤ q)
    (hn : n ≤ q ^ s) (hY : (1-1/√(q:ℝ)) * (q:ℝ)^s ≤ N)
    (ha : (a:ℝ) * min (n:ℝ) (N:ℝ) ≤ (q:ℝ) * E) :
    (1-1/√(q:ℝ)) * a * n ≤ (q:ℝ) * E := by
  refine le_trans ?_ ha
  rw [mul_comm _ (a : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg a)
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have he : 1 / √(q) ≤ 1 := one_div_le_one_div_of_le
    (by norm_num : (0 : ℝ) < 1) (by simpa using Real.sqrt_le_sqrt hq₁) |>.trans (by norm_num)
  exact le_min (mul_le_of_le_one_left (by positivity) (by simp))
    ((mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (sub_nonneg.mpr he)).trans hY)

/-- The density loss is independent of the two dimensions and of the exponent parameter. -/
theorem sided_finite (K : Type*) [Field K] [Fintype K] (hq : 2^40 ≤ Fintype.card K)
    (hs : 2 ≤ s) (hT : 2*s^2 ≤ T) (hw : w = extra s T 0)
    (hm : (m : ℝ)^s ≤ (Fintype.card K : ℝ)^((T : ℝ)/2))
    (hn : n ≤ Fintype.card K ^ s) (ht : 2^(s+w) * degreeProduct T w < t) :
    ∃ A : Fin m → Fin n → Prop, avoids A s t ∧
      (1 - 1 / √(Fintype.card K)) * m * n ≤ (Fintype.card K : ℝ) * ones A := by
  obtain ⟨Y,hY,F,hF⟩ := sided_array K hq hs hT hw hm
  obtain ⟨A,hA,ha⟩ := select_matrix (by omega) hF ht n
  refine ⟨A,hA,?_⟩
  exact size_transfer (by omega) hn hY (by exact_mod_cast ha)

end Thresholds.Sided
