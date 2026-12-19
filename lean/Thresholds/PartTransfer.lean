import Thresholds.PartDefs
import Thresholds.AppExtremal

/-! Restricting transversal colourings and choosing a prime for a prescribed part size. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Partite

open Filter Real

/-- Restrict the vertex labels along an embedding without changing the palette. -/
theorem pull {K X : Type*} [Finite X] {d k S J L : ℕ} {χ : (Fin d → X) → K} {Y : Set X}
    (hf : fits χ Y S J L) (u : Fin k ↪ X) (hu : ∀ i, u i ∈ Y) :
    fits (fun x => χ (u ∘ x)) Set.univ S J L := by
  intro p E hi hs _ γ
  have hi' : distinct p (fun i => u ∘ E i) := by
    intro i j h
    exact hi i j (fun a ha => u.injective (h a ha))
  have hs' : short p (fun i => u ∘ E i) J := by
    intro a ha
    change (Set.range (u ∘ fun i => E i a)).ncard ≤ J
    rw [Set.range_comp, Set.ncard_image_of_injective _ u.injective]
    exact hs a ha
  have hb := hf p _ hi' hs' (fun i a _ => hu (E i a)) γ
  refine (Set.ncard_le_ncard_of_injOn u ?_ u.injective.injOn).trans hb
  rintro x ⟨_, hx⟩
  refine ⟨hu x, fun i => ?_⟩
  rw [← Function.comp_update]
  exact hx i

theorem restrict {K X : Type*} [Finite X] {d k S J L : ℕ} {χ : (Fin d → X) → K} {Y : Set X}
    (hf : fits χ Y S J L) (hk : k ≤ Y.ncard) {q : ℕ} (e : K ≃ Fin q) :
    possible (Fin q) d S J L k := by
  let _ := Fintype.ofFinite Y
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Y)
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hk)
  let u : Fin k ↪ X := f.trans (Function.Embedding.subtype _)
  have hu (x) : u x ∈ Y := (f x).property
  refine ⟨fun a => e (χ (u ∘ a)), ?_⟩
  intro p E hi hs hE γ
  simpa only [Function.comp_apply, e.eq_symm_apply] using
    pull hf u hu p E hi hs hE (e.symm ∘ γ)

theorem sample_parts {d S J L h : ℕ} (hS : 2 ≤ S) (hh : 0 < h)
    (hparts : ∀ᶠ q : ℕ in atTop, q.Prime → ∀ k : ℕ,
      (∀ N, Colour.sizeOK q S N → k ≤ N) → possible (Fin q) d S J L k)
    {η : ℝ} (he : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∃ q : ℕ, 0 < q ∧ h ≤ q ∧ possible (Fin q) d S J L k ∧
      ((h : ℝ) - η) * (k : ℝ)^((d : ℝ) - 1/(S : ℝ)) ≤ (h : ℝ) * (k : ℝ)^d / q := by
  obtain ⟨δ, hδ, hδ', Q, hN⟩ :=
    App.copy_estimate d hS (le_refl 1) (by positivity : 0 < η / (h : ℝ))
  obtain ⟨P, hP⟩ := eventually_atTop.mp hparts
  have lim := (App.root_growth hS).const_mul_atTop (show 0 < 1 + δ by positivity)
  filter_upwards [hN, eventually_ge_atTop 1,
    lim.eventually (prime_above hδ (max Q (max P h)) 2)] with k hne hk hpr
  obtain ⟨q, hp, hq, hlo, hhi, hv⟩ := hpr
  have hq' := le_of_max_le_right hq
  refine ⟨q, hp.pos, le_of_max_le_right hq', hP q (le_of_max_le_left hq') hp k
    (fun _ hsize => Colour.large_enough hk hS hδ hδ' hlo hv hsize), ?_⟩
  have hl := hne q (le_of_max_le_left hq) (by rwa [pow_two, mul_assoc])
  simp only [Nat.cast_one] at hl
  have hd : (k.descFactorial d : ℝ) ≤ (k : ℝ)^d := by exact_mod_cast Nat.descFactorial_le_pow k d
  calc
    _ = (h : ℝ) * ((1 - η / h) * (k : ℝ)^((d : ℝ) - 1/(S : ℝ))) := by
      rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ (by positivity : (h : ℝ) ≠ 0)]
    _ ≤ (h : ℝ) * ((k.descFactorial d : ℝ) * (q : ℝ)^(-(1 : ℝ))) := by
      refine mul_le_mul_of_nonneg_left (hl.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ ≤ (h : ℝ) * ((k : ℝ)^d * (q : ℝ)^(-(1 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity)
    _ = _ := by rw [rpow_neg_one, ← mul_assoc, div_eq_mul_inv]

end Thresholds.Partite
