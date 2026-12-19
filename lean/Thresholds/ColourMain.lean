import Thresholds.ColourAmbient
import Thresholds.ColourClean
import Thresholds.ColourCost
import Thresholds.ColourJoin
import Thresholds.ColourTransfer

/-! The large-parameter construction. We control failure on every eligible subset
of the raw vertex set, before choosing the vertices or the functional. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Colour

open Module Thresholds.Clean Thresholds.Geo Real

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {B R P S w T d : ℕ}

abbrev vertex (K : Type*) [Field K] (B R w : ℕ) :=
  evaluation K (polyH K B (Fin.natAdd R : Fin w → Fin (R+w)))

abbrev Attempt (K : Type*) [Field K] (B R P S w T : ℕ) :=
  (Fin P → Aux K B R w) × Geo.Draw K B R S w T

def conflict (L : ℕ) (c : Fin P → Aux K B R w) (z : Geo.Draw K B R S w T)
    (G : Paint K (MainEq K B R w) d) : Prop :=
  ∃ U : Set (Point K (R+w) B), U ⊆ solutions c z.1 z.2 ∧ strong K (vertex K B R w) S U ∧
    ¬ fits (paint (vertex K B R w) G) U d S L

def spoilt (K : Type*) [Field K] [Fintype K] [DecidableEq K] (B R P S w T d L : ℕ) :
    Set (Attempt K B R P S w T × Paint K (MainEq K B R w) d) :=
  {a | goodCone (AlgebraicClosure K) (S+S) a.1.1 ∧ conflict L a.1.1 a.1.2 a.2}


theorem conditional_failure (c : Fin P → Aux K B R w) (hd : 2 ≤ d)
    (hq : 5 ≤ Fintype.card K) (hdq : d-1 ≤ Fintype.card K)
    (hN : P+(S+S) = B+R) (hc : goodCone (AlgebraicClosure K) (S+S) c)
    (hS : 2 ≤ S) (hSB : S ≤ B-P) (hT : 2*(B+R)^2 ≤ T) (hw : w = extra S T R) :
    prob {z : Geo.Draw K B R S w T × Paint K (MainEq K B R w) d |
        conflict ⌊width B R P w T⌋₊ c z.1 z.2} ≤
      (Fintype.card K:ℝ) ^ budget d S (B+R+w) * Geo.failure (Fintype.card K) (B+R+w) w T := by
  obtain ⟨a,ha⟩ := main_one K B R w
  have hb : Nat.card (Point K (R+w) B) ≤ Fintype.card K ^ (B+R+w) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
      Nat.card_eq_fintype_card, ← pow_add, show R+w+B = B+R+w by omega]
  exact ambient (by omega) hdq hb a ha (fun z : Geo.Draw K B R S w T => solutions c z.1 z.2)
    (by unfold Geo.failure; positivity) (main_failure c hq hN hc hS hSB hT hw)


theorem spoilt_bound (K : Type*) [Field K] [Fintype K] [DecidableEq K] (hd : 2 ≤ d)
    (hq : 5 ≤ Fintype.card K) (hdq : d-1 ≤ Fintype.card K)
    (hN : P+(S+S) = B+R)
    (hS : 2 ≤ S) (hSB : S ≤ B-P) (hT : 2*(B+R)^2 ≤ T) (hw : w = extra S T R) :
    prob (spoilt K B R P S w T d ⌊width B R P w T⌋₊) ≤
      (Fintype.card K:ℝ) ^ budget d S (B+R+w) * Geo.failure (Fintype.card K) (B+R+w) w T := by
  let Z := Geo.Draw K B R S w T
  let G := Paint K (MainEq K B R w) d
  let C := Fin P → Aux K B R w
  let : Finite G := Module.finite_of_finite K
  let e : (Z × G) × C ≃ (C × Z) × G :=
    (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _).symm
  apply le_trans (prob_product e _ ∅
    (r := (Fintype.card K:ℝ) ^ budget d S (B+R+w) * Geo.failure (Fintype.card K) (B+R+w) w T)
    (by unfold Geo.failure; positivity) ?_)
  · simp [prob]
  intro c _
  by_cases hc : goodCone (AlgebraicClosure K) (S+S) c
  · exact (prob_mono (fun _ h => h.2)).trans (conditional_failure c hd hq hdq hN hc hS hSB hT hw)
  · refine (prob_mono (T := ∅) (fun _ h => (hc h.1).elim)).trans ?_
    simp only [prob, Set.ncard_empty, Nat.cast_zero, zero_div]
    unfold Geo.failure
    positivity


private theorem main_sizes {J S : ℕ} (hJ : J ≤ S) :
    yCount S J + cubicRows J = 2*S + lowerCuts J := by
  have h := yCount_sum hJ 0
  omega

private theorem main_extra (d : ℕ) (hS : 32 ≤ S) :
    extensionRows d S = extra S (mainTarget d S) (cubicRows S) := by
  have hp : 0 < cubicRows S := Nat.ceil_pos.mpr (by positivity)
  rw [extensionRows, extra, ite_eq_right hp.ne']

/-- Failure together with the cone condition, without conditioning on the point set. -/
theorem main_probability (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hd : 2 ≤ d) (hS : 32 ≤ S) (hw : extensionRows d S ≤ 4*S)
    (hq : 5 ≤ Fintype.card K) (hdq : d-1 ≤ Fintype.card K) :
    prob (spoilt K (yCount S S) (cubicRows S) (lowerCuts S) S
      (extensionRows d S) (mainTarget d S) d (level d S)) ≤
    (Fintype.card K:ℝ)^(-((S:ℝ)^2)-2) := by
  have hM := main_sizes (S := S) le_rfl
  obtain ⟨_,hB,hT,_,_⟩ := construction_sizes hd hS (K := S) le_rfl
  have hl : level d S = ⌊width (yCount S S) (cubicRows S) (lowerCuts S)
      (extensionRows d S) (mainTarget d S)⌋₊ := by
    rw [level, ite_eq_left ⟨hS,hw⟩, width, hM, highProduct]
  rw [hl]
  refine (spoilt_bound (B := yCount S S) K hd hq hdq (by omega) (by omega) hB (by rw [hM]; exact hT)
    (main_extra d hS)).trans ?_
  rw [hM]
  exact construction_union (by exact_mod_cast (by omega : 2 ≤ Fintype.card K)) hd hS le_rfl hw

/-- Control the retained vertices and the auxiliary cone for arbitrary tuple
length `J ≤ S` and any terminal parameters satisfying the row bound. -/
theorem vertex_errors_at (K : Type*) [Field K] [Fintype K] {d S J w T : ℕ}
    (hd : 2 ≤ d) (hS : 32 ≤ S) (hJ : J ≤ S) (hw : 21 * √(S : ℝ) ≤ w)
    (hq : 2*S < Fintype.card K) :
    let B := yCount S J
    let R := cubicRows J
    let P := lowerCuts J
    prob {a : Attempt K B R P S w T | ¬ (niceAt K B R P S w T J a.1 a.2 ∧
        goodCone (AlgebraicClosure K) (S+S) a.1)} ≤
      36 / √(Fintype.card K) + 1 / (Fintype.card K:ℝ) := by
  intro B R P
  have hM : B + R = 2*S + P := main_sizes hJ
  obtain ⟨hP,hB,_,hB',_⟩ := construction_sizes hd hS hJ
  have hc := (aux_failure (B := B) (P := P) (N := S+S) K
    (AlgebraicClosure K) w (by omega) hP (by unfold B yCount P; omega)).trans
      (auxiliary_cost hB' (Fintype.one_lt_card (α := K)))
  rw [← prob_fst (β := Geo.Draw K B R S w T)] at hc
  refine (prob_split ?_).trans (add_le_add (nice_failure_at K (T := T) hS hJ hw hq) hc)
  intro a ha
  exact or_iff_not_imp_left.mpr fun h hh => ha ⟨not_not.mp h,hh⟩

theorem vertex_errors (K : Type*) [Field K] [Fintype K]
    (hd : 2 ≤ d) (hS : 32 ≤ S) (hq : 2*S < Fintype.card K) :
    let B := yCount S S
    let R := cubicRows S
    let P := lowerCuts S
    let T := mainTarget d S
    let w := extensionRows d S
    prob {a : Attempt K B R P S w T | ¬ (nice K B R P S w T a.1 a.2 ∧
        goodCone (AlgebraicClosure K) (S+S) a.1)} ≤
      36 / √(Fintype.card K) + 1 / (Fintype.card K:ℝ) :=
  vertex_errors_at K (T := mainTarget d S) hd hS le_rfl (extension_lower hd (by omega)) hq

end Thresholds.Colour
