import Thresholds.Systems
import Thresholds.LeadRestricted
import Thresholds.LeadQuad
import Thresholds.LeadZTrace

/-! Tracing components with a fixed annihilator of the projected orbit. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo

open MvPolynomial Thresholds.Clean Module

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {B R w P N : ℕ}

def yLarge (L : Type*) [Field L] [Algebra K L] (k u : ℕ) (c : Fin P → Aux K B R w)
    (U : Submodule K (Fin B → K)) : Set (Fin N → MainEq K B R w) :=
  {x | ∃ p ∈ (stage (cone L c) (mainForm L) x).minimalPrimes,
    k ≤ dim p ∧ indepOn p Sum.inr u ∧ ann K (orbit K p Sum.inr) = U}

variable {p q : Ideal (Poly L R B)} {c : Fin P → Aux K B R w}
    {U : Submodule K (Fin B → K)} {j : ℕ}

private theorem y_ann_mono (h : q ≤ p) :
    ann K (orbit K q Sum.inr) ≤ ann K (orbit K p Sum.inr) := by
  intro a ha
  apply mem_ann.mpr
  rintro y ⟨x, hx, g, hy⟩
  have hx' : x ∈ zeroLocus L q :=
    mem_zeroLocus_iff.mpr fun f hf => mem_zeroLocus_iff.mp hx f (h hf)
  exact mem_ann.mp ha y ⟨x, hx', g, hy⟩

private theorem restricted_dim (hc : goodCone L N c) (hj : finrank K U + j = B)
    (hp : p.IsPrime) (h : yIdeal L R U ⊔ cone L c ≤ p) :
    dim p ≤ min N (R + j) := by
  obtain ⟨hU, hc'⟩ := sup_le_iff.mp h
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hc'
  have hdim : dim p ≤ dim q := by
    rcases hqp.eq_or_lt with he | hlt
    · rw [he]
    exact (dim_strict hq.1.1 hp hlt).le
  have hrel := dim_yIdeal hp hU
  exact le_min (hdim.trans (hc q hq)) (by omega)

variable [IsAlgClosed L]

private theorem y_ann_ideal (hp : p.IsPrime) :
    yIdeal L R (ann K (orbit K p Sum.inr)) ≤ p := by
  rw [yIdeal, Ideal.span_le]
  rintro _ ⟨a, ha, rfl⟩
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := L) p]
  apply mem_vanishingIdeal_iff.mpr
  intro x hx
  have hy : (fun i => x (.inr i)) ∈ orbit K p Sum.inr :=
    ⟨x, hx, AlgEquiv.refl, rfl⟩
  simpa [yForm, aeval_eq_eval] using mem_ann.mp ha _ hy

theorem y_ann_le {u : ℕ} (hp : p.IsPrime) (hi : indepOn p Sum.inr u) :
    u + finrank K (ann K (orbit K p Sum.inr)) ≤ B :=
  indep_yIdeal (y_ann_ideal hp) hi

/-- Adding relations already in a minimal prime preserves its minimality. -/
private theorem restricted_minimal {x : Fin N → MainEq K B R w}
    (hp : p ∈ (stage (cone L c) (mainForm L) x).minimalPrimes)
    (ha : ann K (orbit K p Sum.inr) = U) :
    p ∈ (stage (yIdeal L R U ⊔ cone L c) (mainForm L) x).minimalPrimes := by
  have hU : yIdeal L R U ≤ p := by rw [← ha]; exact y_ann_ideal hp.1.1
  rw [stage, sup_assoc]
  refine ⟨⟨hp.1.1, sup_le hU hp.1.2⟩, ?_⟩
  intro q hq hqp
  exact hp.2 ⟨hq.1, le_sup_right.trans hq.2⟩ hqp

theorem y_trace_empty (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L]
    {u k j : ℕ} {c : Fin P → Aux K B R w}
    (hN : P + N = B + R) (hc : goodCone L N c) (U : Submodule K (Fin B → K))
    (hj : finrank K U + j = B) (ht : N < k + (B - P - j)) :
    yLarge (N := N) L k u c U = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨p, hp, hk, _, ha⟩
  have hs := restricted_minimal hp ha
  have hd := restricted_dim hc hj hp.1.1 (le_sup_left.trans hs.1.2)
  omega

variable [Fintype K]

/-- Impose the final annihilator at the start. Along any branch leading to
this component, the earlier annihilators are contained in the final one. -/
theorem y_trace (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L]
    {u k j : ℕ} {c : Fin P → Aux K B R w}
    (hN : P + N = B + R) (hc : goodCone L N c) (U : Submodule K (Fin B → K))
    (hj : finrank K U + j = B) :
    prob (yLarge (N := N) L k u c U) ≤
      2 ^ N * ((3 : ℝ) ^ (B + R) *
        (Fintype.card K : ℝ) ^ (-((j : ℝ) * ((u : ℝ) + 1) / 2))) ^ (k + (B - P - j)) := by
  classical
  let : Finite (MainEq K B R w) := Module.finite_of_finite K
  let : Fintype (MainEq K B R w) := Fintype.ofFinite _
  let I := yIdeal L R U ⊔ cone L c
  let G : Ideal (Poly L R B) → Prop := fun p =>
    indepOn p Sum.inr u ∧ ann K (orbit K p Sum.inr) = U
  let E : ℕ → Ideal (Poly L R B) → Prop := fun _ q =>
    indepOn q Sum.inr u ∧ ann K (orbit K q Sum.inr) ≤ U
  let S := yForm (K := K) L R '' (U : Set (Fin B → K))
  have hS : ∀ f ∈ S, f.totalDegree ≤ 1 := by
    rintro _ ⟨a, _, rfl⟩
    exact yForm_degree a
  refine (prob_mono ?_).trans (trace_many (A := fun _ => MainEq K B R w)
    (I := I) (g := mainForm L) (D := min N (R + j)) (u := k) G E
    (fun _ hq => restricted_dim hc hj hq.1.1 hq.1.2)
    (by omega) (by positivity) (by positivity) (main_stage_components L c S hS hN) ?_ ?_)
  · rintro x ⟨p, hp, hk, hi, ha⟩
    exact ⟨p, restricted_minimal hp ha, hk, hi, ha⟩
  · rintro i _ y p hp ⟨hi, ha⟩
    have hd := Submodule.finrank_mono ha
    exact quadratic_bound K w hp.1.1 hi (j := j) (by omega)
  · rintro p _ ⟨hi, ha⟩ i _ y q _ hqp
    exact ⟨indepOn_mono hqp hi, (y_ann_mono hqp).trans_eq ha⟩

end Thresholds.Geo
end
