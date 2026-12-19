import Thresholds.CutSeqDefs

/-! Probability bounds for successive incidences with minimal primes. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo

open Thresholds.Clean

theorem prob_cover {α ι : Type*} [Finite α] [Nonempty α] [Fintype ι]
    (S : Set α) (T : ι → Set α) (hc : ∀ x ∈ S, ∃ i, x ∈ T i) :
    prob S ≤ ∑ i, prob (T i) := by
  choose w hw using fun x : S => hc x.val x.property
  let f (x : S) : Σ i, ↥(T i) := ⟨w x, x.val, hw x⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun z : Σ i, ↥(T i) => z.2.val) h)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma] at h
  simp only [Nat.card_coe_set_eq] at h
  unfold prob
  rw [← Finset.sum_div]
  have ha : (0 : ℝ) < Nat.card α := by exact_mod_cast Nat.card_pos
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) ha.le

variable {A : ℕ → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {n : ℕ}

/-- For a fixed test, exchange its coordinate with an auxiliary independent
choice. This preserves the prefix used to select the event. -/
private theorem prob_hit (F : (i : ℕ) → ((j : Fin i) → A j) → Set (A i))
    (i : Fin n) {p : ℝ} (h : ∀ y, prob (F i y) ≤ p) :
    prob {x : (j : Fin n) → A j | i ∈ hits F x} ≤ p := by
  let Ω := (j : Fin n) → A j
  let S := {x : Ω | i ∈ hits F x}
  let pre (x : Ω) (j : Fin i.val) := x (Fin.castLE i.isLt.le j)
  have hpre (x : Ω) (a : A i) : pre (Function.update x i a) = pre x := by
    funext j
    exact Function.update_of_ne (show Fin.castLE i.isLt.le j ≠ i from fun he =>
      j.isLt.ne (congrArg Fin.val he)) a x
  let W := Σ x : Ω, ↥(F i (pre x))
  let f (z : S × A i) : W :=
    ⟨Function.update z.1.val i z.2, z.1.val i, by
      rw [hpre]
      exact (mem_hits F).mp z.1.property⟩
  let back (z : W) : Ω × A i := (Function.update z.1 i z.2.val, z.1 i)
  have hf : Function.Injective f := by
    intro u v he
    have hrec (z : S × A i) : back (f z) = (z.1.val, z.2) := by simp [back, f]
    have hh := congrArg back he
    rw [hrec, hrec, Prod.mk.injEq] at hh
    exact Prod.ext (Subtype.ext hh.1) hh.2
  have hcard := Nat.card_le_card_of_injective f hf
  unfold W at hcard
  rw [Nat.card_prod, Nat.card_sigma] at hcard
  simp only [Nat.card_coe_set_eq] at hcard
  have hcast : (S.ncard : ℝ) * Nat.card (A i) ≤ ∑ x : Ω, ((F i (pre x)).ncard : ℝ) := by
    exact_mod_cast hcard
  have ha : (0 : ℝ) < Nat.card (A i) := by exact_mod_cast Nat.card_pos
  have ho : (0 : ℝ) < Nat.card Ω := by exact_mod_cast Nat.card_pos
  have hb := hcast.trans (Finset.sum_le_sum (fun x _ => (div_le_iff₀ ha).mp (h (pre x))))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hb
  change (S.ncard : ℝ) / Nat.card Ω ≤ p
  rw [div_le_iff₀ ho, ← mul_le_mul_iff_left₀ ha]
  exact hb.trans_eq (by ring)

theorem any_hit_sum (F : (i : ℕ) → ((j : Fin i) → A j) → Set (A i))
    {p : ℕ → ℝ} (h : ∀ i < n, ∀ y, prob (F i y) ≤ p i) :
    prob {x : (j : Fin n) → A j | (hits F x).Nonempty} ≤ ∑ i : Fin n, p i := by
  apply (prob_cover _ (fun i : Fin n => {x : (j : Fin n) → A j | i ∈ hits F x})
    (fun _ hx => hx)).trans
  exact Finset.sum_le_sum fun i _ => prob_hit F i (h i i.isLt)

variable {K σ : Type*} [Field K] [Fintype σ] {I : Ideal (MvPolynomial σ K)}
  {g : ∀ i, A i → MvPolynomial σ K} {E : ℕ → Ideal (MvPolynomial σ K) → Prop}
  {C r : ℝ}

private theorem incident_at {i : ℕ} (y : (j : Fin i) → A j) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hc : ((stage I g y).minimalPrimes.ncard : ℝ) ≤ C)
    (hp : ∀ p ∈ (stage I g y).minimalPrimes, E i p → prob {a | g i a ∈ p} ≤ r) :
    prob (incident I g E i y) ≤ C * r := by
  let P := (stage I g y).minimalPrimes
  let : Fintype P := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (stage I g y)).fintype
  let T (p : P) := {a | E i p.val ∧ g i a ∈ p.val}
  have hT (p : P) : prob (T p) ≤ r := by
    by_cases he : E i p.val
    · simpa [T, he] using hp p.val p.property he
    · simpa [T, he, prob] using hr
  have hcover : ∀ a ∈ incident I g E i y, ∃ p : P, a ∈ T p := by
    rintro a ⟨p, hmem, hE, hg⟩
    exact ⟨⟨p, hmem⟩, hE, hg⟩
  apply (prob_cover _ T hcover).trans
  apply (Finset.sum_le_sum (fun p _ => hT p)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]
  exact mul_le_mul hc le_rfl hr hC

/-- Union over the minimal primes that satisfy the prescribed test. -/
theorem incident_bound (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hc : ∀ i < n, ∀ y : (j : Fin i) → A j, ((stage I g y).minimalPrimes.ncard : ℝ) ≤ C)
    (hp : ∀ i < n, ∀ y : (j : Fin i) → A j, ∀ p ∈ (stage I g y).minimalPrimes,
      E i p → prob {a | g i a ∈ p} ≤ r) :
    ∀ i < n, ∀ y : (j : Fin i) → A j, prob (incident I g E i y) ≤ C * r :=
  fun i hi y => incident_at y hC hr (hc i hi y) (hp i hi y)

theorem incident_many (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hc : ∀ i < n, ∀ y : (j : Fin i) → A j, ((stage I g y).minimalPrimes.ncard : ℝ) ≤ C)
    (hp : ∀ i < n, ∀ y : (j : Fin i) → A j, ∀ p ∈ (stage I g y).minimalPrimes,
      E i p → prob {a | g i a ∈ p} ≤ r) (k : ℕ) :
    prob {x : (j : Fin n) → A j | k ≤ (hits (incident I g E) x).card} ≤
      2 ^ n * (C * r) ^ k :=
  many_hits _ (mul_nonneg hC hr) (incident_bound hC hr hc hp) k

theorem incident_any (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hc : ∀ i < n, ∀ y : (j : Fin i) → A j, ((stage I g y).minimalPrimes.ncard : ℝ) ≤ C)
    (hp : ∀ i < n, ∀ y : (j : Fin i) → A j, ∀ p ∈ (stage I g y).minimalPrimes,
      E i p → prob {a | g i a ∈ p} ≤ r) :
    prob {x : (j : Fin n) → A j | (hits (incident I g E) x).Nonempty} ≤ n * (C * r) :=
  any_hit _ (mul_nonneg hC hr) (incident_bound hC hr hc hp)

/-- Allow the conditional incidence bound to change at each stage. -/
theorem incident_sum {r : ℕ → ℝ} (hC : 0 ≤ C) (hr : ∀ i < n, 0 ≤ r i)
    (hc : ∀ i < n, ∀ y : (j : Fin i) → A j, ((stage I g y).minimalPrimes.ncard : ℝ) ≤ C)
    (hp : ∀ i < n, ∀ y : (j : Fin i) → A j, ∀ p ∈ (stage I g y).minimalPrimes,
      E i p → prob {a | g i a ∈ p} ≤ r i) :
    prob {x : (j : Fin n) → A j | (hits (incident I g E) x).Nonempty} ≤
      ∑ i : Fin n, C * r i :=
  any_hit_sum _ (p := fun i => C * r i)
    (fun i hi y => incident_at y hC (hr i hi) (hc i hi y) (hp i hi y))

end Thresholds.Geo
