import Thresholds.CutChance
import Thresholds.CutChain
import Thresholds.BezoutZeros

/-! Trace large components through a random intersection, without assuming
that the intermediate schemes are reduced or equidimensional. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo
open MvPolynomial Thresholds.Clean

theorem prob_mono {α : Type*} [Finite α] {S T : Set α} (h : S ⊆ T) : prob S ≤ prob T :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard h)) (Nat.cast_nonneg _)

variable {K σ : Type*} [Field K] [Fintype σ] {A : ℕ → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {n : ℕ}
    {I : Ideal (MvPolynomial σ K)} {g : ∀ i, A i → MvPolynomial σ K}
    {C r : ℝ} {D : ℕ}

theorem trace_many {k u : ℕ} (G : Ideal (MvPolynomial σ K) → Prop)
    (E : ℕ → Ideal (MvPolynomial σ K) → Prop)
    (hi : ∀ q ∈ I.minimalPrimes, dim q ≤ D)
    (hk : D + k ≤ u + n) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hc : ∀ i < n, ∀ y : (j : Fin i) → A j, ((stage I g y).minimalPrimes.ncard : ℝ) ≤ C)
    (hp : ∀ i < n, ∀ y : (j : Fin i) → A j, ∀ p ∈ (stage I g y).minimalPrimes,
      E i p → prob {a | g i a ∈ p} ≤ r)
    (he : ∀ p, p.IsPrime → G p → ∀ i < n, ∀ y : (j : Fin i) → A j,
      ∀ q ∈ (stage I g y).minimalPrimes, q ≤ p → E i q) :
    prob {x : (j : Fin n) → A j | ∃ p ∈ (stage I g x).minimalPrimes, u ≤ dim p ∧ G p} ≤
      2 ^ n * (C * r) ^ k := by
  refine (prob_mono ?_).trans (incident_many hC hr hc hp k)
  rintro x ⟨p, h, hu, hG⟩
  have h' := chain_bound E hi h (he p h.1.1 hG)
  exact show k ≤ (hits (incident I g E) x).card by omega


theorem trace_one (hi : ∀ q ∈ I.minimalPrimes, dim q ≤ D)
    (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hc : ∀ i < n, ∀ y : (j : Fin i) → A j, ((stage I g y).minimalPrimes.ncard : ℝ) ≤ C)
    (hp : ∀ i < n, ∀ y : (j : Fin i) → A j, ∀ p ∈ (stage I g y).minimalPrimes,
      prob {a | g i a ∈ p} ≤ r) :
    prob {x : (j : Fin n) → A j | ∃ p ∈ (stage I g x).minimalPrimes, D < dim p + n} ≤
      n * (C * r) := by
  let E : ℕ → Ideal (MvPolynomial σ K) → Prop := fun _ _ => True
  refine (prob_mono ?_).trans (incident_any (E := E) hC hr hc
    (fun i hi' y p h _ => hp i hi' y p h))
  rintro x ⟨p, h, hu⟩
  have h' := chain_bound E hi h (fun _ _ _ _ _ _ => trivial)
  exact Finset.card_pos.mp (show 0 < (hits (incident I g E) x).card by omega)

theorem finite_failure [IsAlgClosed K] (hi : ∀ q ∈ I.minimalPrimes, dim q ≤ n)
    (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hc : ∀ i < n, ∀ y : (j : Fin i) → A j, ((stage I g y).minimalPrimes.ncard : ℝ) ≤ C)
    (hp : ∀ i < n, ∀ y : (j : Fin i) → A j, ∀ p ∈ (stage I g y).minimalPrimes,
      prob {a | g i a ∈ p} ≤ r) :
    prob {x : (j : Fin n) → A j | ¬ (zeroLocus K (stage I g x)).Finite} ≤
      n * (C * r) := by
  refine (prob_mono ?_).trans (trace_one hi hC hr hc hp)
  intro x hx
  by_contra hn
  apply hx
  apply Bezout.finite_of_point_minimal
  intro p h
  exact dim_zero_point h.1.1 (Nat.eq_zero_of_not_pos
    (fun hdim => hn ⟨p, h, by omega⟩))

end Thresholds.Geo

