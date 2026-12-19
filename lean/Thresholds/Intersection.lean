import Thresholds.CutFailure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Assemble the equations of Lemma 6 and pass from geometric to rational points. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo

open MvPolynomial Thresholds.Clean Thresholds.Bezout

variable {K : Type*} [Field K] {B R P N w T S : ℕ}

def system (c : Fin P → Aux K B R w) (x : Fin N → MainEq K B R w) (t : Terms K B R w T) :
    Fin P ⊕ Fin (N+w) → Poly K (R+w) B :=
  Sum.elim (fun i => (c i).val) (Fin.append (fun i => (x i).val) (fun i => (t i).val))

theorem system_fits (c : Fin P → Aux K B R w) (x : Fin N → MainEq K B R w) (t : Terms K B R w T)
    (i : Fin P ⊕ Fin (N+w)) : system c x t i ∈ cutSpaces K B R P N w T i := by
  rcases i with i | i
  · exact (c i).property
  simp only [system, cutSpaces, family, Sum.elim_inr, afterFirst]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Fin.append_left]
    exact (x j).property
  · rw [Fin.append_right, Fin.append_right]
    exact (t j).property

def solutions (c : Fin P → Aux K B R w) (x : Fin N → MainEq K B R w) (t : Terms K B R w T) :
    Set (Point K (R+w) B) :=
  {y | (∀ i, polyEval K (R+w) B (c i).val y = 0) ∧
    (∀ i, polyEval K (R+w) B (x i).val y = 0) ∧
    (∀ i, polyEval K (R+w) B (t i).val y = 0)}

variable (L : Type*) [Field L] [Algebra K L]

theorem zeros_system (c : Fin P → Aux K B R w) (x : Fin N → MainEq K B R w)
    (t : Terms K B R w T) :
    zeros (fun i => map (algebraMap K L) (system c x t i)) = locus L c x t := by
  ext y
  simp only [zeros, Set.mem_ofPred_eq, system, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Fin.forall_fin_add, Fin.append_left, Fin.append_right, locus, stage, mem_zeroLocus_sup_range,
    initial, zeroLocus_span, Set.forall_mem_range, aeval_eq_eval, mainPoly, termPoly, and_assoc]


theorem solutions_le {c : Fin P → Aux K B R w} {x : Fin N → MainEq K B R w}
    {t : Terms K B R w T} (hfin : (locus L c x t).Finite) :
    (solutions c x t).ncard ≤ (locus L c x t).ncard := by
  let ι (y : Point K (R+w) B) := (algebraMap K L) ∘ Sum.elim y.1 y.2
  have hi : Function.Injective ι := by
    intro y z h
    exact Prod.ext (funext fun j => (algebraMap K L).injective (congrFun h (.inl j)))
      (funext fun j => (algebraMap K L).injective (congrFun h (.inr j)))
  refine Set.ncard_le_ncard_of_injOn ι ?_ hi.injOn hfin
  rintro y ⟨hc,hx,ht⟩
  rw [← zeros_system]
  intro i
  rw [eval_map, show ι y = algebraMap K L ∘ Sum.elim y.1 y.2 by rfl, ← eval₂_comp]
  rw [← polyEval_apply]
  refine (congrArg (algebraMap K L) ?_).trans (map_zero _)
  rcases i with i | i
  · exact hc i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [system, Sum.elim_inr, Fin.append_left] using hx j
  · simpa only [system, Sum.elim_inr, Fin.append_right] using ht j

def width (B R P w T : ℕ) : ℝ :=
  2^(B+R+w) * (3/2)^R * (5/6)^P * degreeProduct T w

theorem locus_width [IsAlgClosed L] {c : Fin P → Aux K B R w} {x : Fin N → MainEq K B R w}
    {t : Terms K B R w T} (hs : P + N = B + R) (hfin : (locus L c x t).Finite) :
    ((locus L c x t).ncard : ℝ) ≤ width B R P w T := by
  rw [← zeros_system] at hfin ⊢
  unfold width degreeProduct
  rw [Nat.cast_prod]
  exact cut_width _ _ (system_fits c x t) hs hfin


def failure (q b w T : ℕ) : ℝ :=
  (q : ℝ)^(-(2 * (T : ℝ))) + (b : ℝ) * 4^b * degreeProduct T w * (q : ℝ)^(-(T : ℝ))

def extra (S T R : ℕ) : ℕ :=
  (if R = 0 then scaleU S T else 2 * scaleU S T) + scaleV T

def excess (c : Fin P → Aux K B R w) : Set (Draw K B R N w T) :=
  {z | width B R P w T < ((solutions c z.1 z.2).ncard : ℝ)}

/-- Lemma 6 on actual coefficient tuples, including both geometric assertions. -/
theorem intersection [Fintype K] [IsAlgClosed L] {c : Fin P → Aux K B R w}
    (hq : 5 ≤ Fintype.card K) (hN : P + N = B + R) (hc : goodCone L N c)
    (hS : 2 ≤ S) (hSB : S ≤ B-P) (hT : 2*(B+R)^2 ≤ T) (hw : w = extra S T R) :
    prob {z : Draw K B R N w T | ¬ (locus L c z.1 z.2).Finite} ≤
        failure (Fintype.card K) (B+R+w) w T ∧
      (∀ z : Draw K B R N w T, (locus L c z.1 z.2).Finite →
        ((locus L c z.1 z.2).ncard : ℝ) ≤ width B R P w T) := by
  exact ⟨random_intersection L hq hN hc hS hSB hT (u := scaleU S T) rfl rfl hw
    (scaleV_fourth T), fun _ => locus_width L hN⟩

theorem excess_probability [Fintype K] [IsAlgClosed L] {c : Fin P → Aux K B R w}
    (hq : 5 ≤ Fintype.card K) (hN : P + N = B + R) (hc : goodCone L N c)
    (hS : 2 ≤ S) (hSB : S ≤ B-P) (hT : 2*(B+R)^2 ≤ T) (hw : w = extra S T R) :
    prob (excess (N := N) (T := T) c) ≤ failure (Fintype.card K) (B+R+w) w T := by
  obtain ⟨h,h'⟩ := intersection L hq hN hc hS hSB hT hw
  refine (prob_mono ?_).trans h
  intro z hz hfin
  exact not_lt_of_ge ((Nat.cast_le.mpr (solutions_le L hfin)).trans (h' z hfin)) hz

end Thresholds.Geo

