import Thresholds.ColourSlice
import Thresholds.LocalAvoid
import Thresholds.SidedArray

/-! Fix the column equations once. Forbidden lists of rows can then be
arbitrarily numerous if few pass through any prescribed position and row. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Sided

open Thresholds.Clean Thresholds.Geo Real

variable {K : Type*} [Field K] [Fintype K] {s w T m d n t : ℕ}

def pinned (W : Set (Fin s ↪ Fin m)) (d : ℕ) : Prop :=
  ∀ (i : Fin s) (x : Fin m), {r | r ∈ W ∧ r i = x}.ncard ≤ d

def conflict (L : ℕ) (z : Terms K s 0 w T) : Set (Fin s → MainEq K s 0 w) :=
  {v | ∃ a : Fin s → K, (v,z) ∈ bad L (Function.Embedding.refl _) a}

private theorem conflict_bound (K : Type*) [Field K] [Fintype K] (hq : 5 ≤ Fintype.card K)
    (hs : 2 ≤ s) (hT : 2*s^2 ≤ T) (hw : w = extra s T 0) :
    let L := 2^(s+w) * degreeProduct T w
    prob {z : Terms K s 0 w T × (Fin s → MainEq K s 0 w) | z.2 ∈ conflict L z.1} ≤
      (Fintype.card K:ℝ)^s * Geo.failure (Fintype.card K) (s+w) w T := by
  intro L
  let e := Equiv.prodComm (Terms K s 0 w T) (Fin s → MainEq K s 0 w)
  have h (a : Fin s → K) : prob (e ⁻¹' bad L (Function.Embedding.refl _) a) ≤
      Geo.failure (Fintype.card K) (s+w) w T := by
    rw [prob_equiv]
    exact bad_bound hq hs hT hw _ _
  refine (prob_many {z : Terms K s 0 w T × (Fin s → MainEq K s 0 w) | z.2 ∈ conflict L z.1}
    (fun a => e ⁻¹' bad L (Function.Embedding.refl _) a)
    (fun _ ⟨a,ha⟩ => ⟨a,ha⟩) h).trans ?_
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.cast_pow]

theorem local_array (K : Type*) [Field K] [Fintype K] (hq : 2^40 ≤ Fintype.card K)
    (hs : 2 ≤ s) (hT : 2*s^2 ≤ T) (hw : w = extra s T 0) :
    ∃ Y : Set (Point K (0+w) s),
      (1 - 1 / √(Fintype.card K)) * (Fintype.card K:ℝ)^s ≤ Y.ncard ∧
      ∀ {m d : ℕ} (W : Set (Fin s ↪ Fin m)), pinned W d →
        (d:ℝ) ≤ (Fintype.card K:ℝ)^((T:ℝ)/2) →
        ∃ F : Fin m → Y → K, controlsOn F W (2^(s+w)*degreeProduct T w) := by
  let L := 2^(s+w)*degreeProduct T w
  let q := Fintype.card K
  have hq' : (2:ℝ) < q := by exact_mod_cast (show 2 < Fintype.card K by omega)
  have hf := (few_columns K w T hs).trans_lt
    (one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<2) hq')
  have hc := conflict_bound K (by omega) hs hT hw
  obtain ⟨z,hz,hb⟩ := Colour.good_slice (by unfold Geo.failure; positivity) hf hc
  refine ⟨columns z,le_of_not_gt hz,?_⟩
  intro m d W hW hd
  have h1 : (1:ℝ) ≤ (q:ℝ)^((T:ℝ)/2) := one_le_rpow (by linarith) (by positivity)
  have hd' : ((max d 1:ℕ):ℝ) ≤ (q:ℝ)^((T:ℝ)/2) := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hd h1
  have hW' : pinned W (max d 1) := fun i x => (hW i x).trans (le_max_left _ _)
  have hp : 4 * (s:ℝ)^2 * (max d 1:ℕ) * prob (conflict L z) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity :
      0 ≤ 4 * (s:ℝ)^2 * (max d 1:ℕ))).trans ?_
    convert local_cost hq hs hT hw (by positivity) hd' using 1
    ring
  obtain ⟨v,hv⟩ := avoid_local (by omega) (by omega) hW' hp
  refine ⟨fun i y => polyEval K (0+w) s (v i).val y.val,?_⟩
  intro r hr a
  have hbad : ((fun i => v (r i)),z) ∉ bad L (Function.Embedding.refl _) a :=
    fun h => hv r hr ⟨a,h⟩
  unfold bad at hbad
  rw [Set.mem_ofPred_eq] at hbad
  refine le_trans ?_ (le_of_not_gt hbad)
  exact Set.ncard_le_ncard_of_injOn Subtype.val (fun y hy => ⟨y.property,hy⟩)
    Subtype.val_injective.injOn (Set.toFinite _)

end Thresholds.Sided

