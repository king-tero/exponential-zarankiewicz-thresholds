import Thresholds.AppProduct

/-! Exponential moment bound for disjoint words in a uniform random colouring. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Thresholds.Clean Thresholds.Geo

private theorem bernoulli_tail {Ω X : Type*} [Finite Ω] [Fintype X]
    (S : Ω → Set X) {p : ℝ}
    (hp : ∀ T : Finset X, prob {ω | ∀ x ∈ T, x ∈ S ω} = p ^ T.card)
    (t : ℕ) {δ : ℝ} (hd : 0 < δ) :
    prob {ω | t ≤ (S ω).ncard} ≤ (1 + δ*p)^Fintype.card X / (1+δ)^t := by
  classical
  let _ := Fintype.ofFinite Ω
  let D (T : Finset X) := {ω | ∀ x ∈ T, x ∈ S ω}
  let B := {ω | t ≤ (S ω).ncard}
  have expand (ω : Ω) :
      (1+δ)^(S ω).ncard = ∑ T : Finset X, δ^T.card * mark (D T) ω := by
    have he : (Finset.univ.filter fun T : Finset X => ω ∈ D T) = (S ω).toFinset.powerset := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, D, Set.mem_ofPred_eq,
        Finset.mem_powerset, Finset.subset_iff, Set.mem_toFinset]
    simp only [mark, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, he, Set.ncard_eq_toFinset_card']
    simpa only [one_pow, mul_one, add_comm δ] using
      (Finset.sum_pow_mul_eq_add_pow δ 1 (S ω).toFinset).symm
  have hbound (ω : Ω) : mark B ω * (1+δ)^t ≤ (1+δ)^(S ω).ncard := by
    by_cases hω : ω ∈ B
    · rw [mark, ite_eq_left hω, one_mul]
      exact pow_le_pow_right₀ (by linarith) hω
    · rw [mark, ite_eq_right hω, zero_mul]
      positivity
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (∑ ω, mark B ω * (1+δ)^t) / Nat.card Ω := by
      rw [← Finset.sum_mul, sum_mark, prob, div_mul_eq_mul_div]
    _ ≤ (∑ ω, (1+δ)^(S ω).ncard) / Nat.card Ω :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => hbound ω) (Nat.cast_nonneg _)
    _ = ∑ T : Finset X, δ^T.card * prob (D T) := by
      simp_rw [expand]
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro T _
      rw [← Finset.mul_sum, sum_mark, prob, mul_div_assoc]
    _ = _ := by
      simp only [D, hp, ← mul_pow]
      simpa only [one_pow, mul_one, add_comm (δ*p)] using
        Fintype.sum_pow_mul_eq_add_pow X (δ*p) 1

theorem word_tail {X Y I K : Type*} [Fintype X] [Finite Y] [Fintype I] [Fintype K] [Nonempty K]
    (f : X × I → Y) (hf : Function.Injective f) (C : Set K) (t : ℕ) {δ : ℝ} (hd : 0 < δ) :
    prob {g : Y → K | t ≤ {x : X | ∀ i, g (f (x,i)) ∈ C}.ncard} ≤
      (1 + δ*((C.ncard : ℝ)/Fintype.card K)^Fintype.card I)^Fintype.card X / (1+δ)^t := by
  refine bernoulli_tail (fun g : Y → K => {x | ∀ i, g (f (x,i)) ∈ C}) ?_ t hd
  intro T
  let a : T × I → X × I := Prod.map Subtype.val id
  have ha : Function.Injective a := Subtype.val_injective.prodMap Function.injective_id
  have h := product_prob (f ∘ a) (hf.comp ha) C
  rw [Fintype.card_prod, Fintype.card_coe, Nat.mul_comm, pow_mul] at h
  simpa only [a, Function.comp_apply, Prod.forall, Prod.map_apply, id_eq,
    Subtype.forall, Set.mem_ofPred_eq] using h

end Thresholds.App
