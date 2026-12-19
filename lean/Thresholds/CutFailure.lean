import Thresholds.LeadUnion
import Thresholds.FibreSteps
import Thresholds.RemainingCount
import Thresholds.RemainingRank

/-! Lemma 6, with the random choices made in the formal polynomial spaces.
Eligibility is checked on an actual prefix. No conditional uniformity of the
remaining coefficients given the final leading cone is needed. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo

open MvPolynomial Thresholds.Clean

abbrev Terms (K : Type*) [Field K] (B R w T : ℕ) :=
  (j : Fin w) → TermEq K B R w T j

abbrev Draw (K : Type*) [Field K] (B R N w T : ℕ) :=
  (Fin N → MainEq K B R w) × Terms K B R w T

variable {K : Type*} [Field K] [Fintype K] {B R P N w S T u v k : ℕ}
    (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L] {c : Fin P → Aux K B R w}

instance aux_finite : Finite (Aux K B R w) := Module.finite_of_finite K
instance main_finite : Finite (MainEq K B R w) := Module.finite_of_finite K
instance term_finite (i : ℕ) : Finite (TermEq K B R w T i) := Module.finite_of_finite K

def wide (c : Fin P → Aux K B R w) (x : Fin N → MainEq K B R w) : Prop :=
  ∃ p ∈ (stage (initial L c) (mainPoly L) x).minimalPrimes, w < dim p

def locus (c : Fin P → Aux K B R w) (x : Fin N → MainEq K B R w)
    (t : Terms K B R w T) : Set (Block (R+w) B → L) :=
  zeroLocus L (stage (stage (initial L c) (mainPoly L) x) (termPoly (T := T) L) t)

theorem main_failure (hN : P+N = B+R) (hc : goodCone L N c)
    (hk : 0 < k) (hw : w = k+v) (hv : 24*T ≤ v^4) :
    prob {x : Fin N → MainEq K B R w | smallCone L k c x ∧ wide L c x} ≤
      N * (4^(B+R+w) * degreeProduct T w * (Fintype.card K : ℝ)^(-(T : ℝ))) := by
  let _ : Fintype (MainEq K B R w) := Fintype.ofFinite _
  let E := fun (_ : ℕ) (p : Ideal (Poly L (R+w) B)) =>
    indepOn p (terminal R w B) (v+1)
  let A := fun _ : ℕ => MainEq K B R w
  refine (prob_mono ?_).trans (incident_any (A := A) (g := mainPoly L) (E := E)
    (by positivity) (by positivity) (main_count L c T hN)
    (fun _ _ _ _ _ he => main_bound K L hv he))
  rintro x ⟨hcone, p, hp, hdim⟩
  let Eall := fun (_ : ℕ) (_ : Ideal (Poly L (R+w) B)) => True
  have h := chain_bound Eall (initial_dim L hc) hp (fun _ _ _ _ _ _ => trivial)
  have hpos : 0 < (hits (incident (initial L c) (mainPoly L) Eall) x).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  obtain ⟨q, hq, _, hf⟩ := (mem_hits _).mp hi
  exact ⟨i, (mem_hits _).mpr ⟨q, hq, prefix_indep L hN hk hw hcone i q hq, hf⟩⟩


theorem term_failure (T : ℕ) (hN : P+N = B+R) {x : Fin N → MainEq K B R w}
    (hx : ¬ wide L c x) :
    prob {t : Terms K B R w T | ¬ (locus L c x t).Finite} ≤
      w * (4^(B+R+w) * degreeProduct T w * (Fintype.card K : ℝ)^(-(T : ℝ))) := by
  let _ : ∀ i, Fintype (TermEq K B R w T i) := fun _ => Fintype.ofFinite _
  refine finite_failure (g := termPoly (T := T) L) (A := TermEq K B R w T)
    (fun p hp => le_of_not_gt (fun h => hx ⟨p,hp,h⟩)) (by positivity) (by positivity)
    (term_count L c x T hN) ?_
  intro i hi y p hp
  exact term_bound K L B R w T hi (term_dim L c x T hN i hi y p hp) hp.1.1

/-- Probability of an infinite set of geometric zeros. The coefficient field
can have arbitrary characteristic, provided it has at least five elements. -/
theorem random_intersection (hq : 5 ≤ Fintype.card K)
    (hN : P + N = B + R) (hc : goodCone L N c)
    (hS : 2 ≤ S) (hSB : S ≤ B-P) (hT : 2*(B+R)^2 ≤ T)
    (hu : u = ⌈√(6 * (T : ℝ) / S)⌉₊)
    (hk : k = if R = 0 then u else 2*u) (hw : w = k+v) (hv : 24*T ≤ v^4) :
    prob {z : Draw K B R N w T | ¬ (locus L c z.1 z.2).Finite} ≤
      (Fintype.card K : ℝ) ^ (-(2 * (T : ℝ))) +
      ((B+R+w : ℕ) : ℝ) * 4^(B+R+w) * degreeProduct T w * (Fintype.card K : ℝ)^(-(T : ℝ)) := by
  have hpos : 0 < k := by
    have ht : 0 < T := by
      have hbr : 0 < B+R := by omega
      have : 0 < 2*(B+R)^2 := by positivity
      omega
    have hu' : 0 < u := by rw [hu]; positivity
    rw [hk]; split <;> omega
  let W := {x : Fin N → MainEq K B R w | wide L c x}
  have hwide := (prob_split (S := W) (T := {x | ¬ smallCone L k c x})
      (U := {x | smallCone L k c x ∧ wide L c x}) (fun x hx => or_iff_not_imp_left.mpr
        (fun hy => ⟨not_not.mp hy, hx⟩))).trans
    (add_le_add (leading_failure L hq hN hc hS hSB hT hu hk)
      (main_failure L hN hc hpos hw hv))
  let S₀ := {z : Draw K B R N w T | ¬ (locus L c z.1 z.2).Finite}
  let e := Equiv.prodComm (Terms K B R w T) (Fin N → MainEq K B R w)
  have hprod := prob_product e S₀ W
    (r := w * (4^(B+R+w) * degreeProduct T w * (Fintype.card K : ℝ)^(-(T : ℝ))))
    (by positivity) (fun x hx => term_failure L T hN (x := x) (c := c) hx)
  refine hprod.trans ((add_le_add hwide le_rfl).trans ?_)
  rw [add_assoc, ← add_mul]
  apply add_le_add le_rfl
  rw [mul_assoc ((↑(B+R+w : ℕ) : ℝ) * _), mul_assoc (↑(B+R+w : ℕ) : ℝ), ← mul_assoc (4^_ : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show N+w ≤ B+R+w by omega)) (by positivity)

end Thresholds.Geo

