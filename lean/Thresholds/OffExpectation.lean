import Thresholds.OffDefs

/-! Factor the sixteenth walk moment over the distinct unordered pairs. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Off

open Finset

variable {K X Ω : Type*} [Fintype K] [Zero K] [DecidableEq K]

private def centred (a : K) : ℝ :=
  (if a = 0 then 1 else 0) - 1 / (Fintype.card K : ℝ)

private theorem centred_sum (K : Type*) [Fintype K] [Zero K] [DecidableEq K] :
    ∑ a : K, centred a = 0 := by
  have hq : (0 : ℝ) < Fintype.card K := by positivity
  simp [centred, sum_sub_distrib, hq.ne']

private theorem centred_square (K : Type*) [Fintype K] [Zero K] [DecidableEq K] :
    ∑ a : K, centred a ^ 2 ≤ 1 := by
  have h (a : K) : centred a ^ 2 ≤
      (if a = 0 then 1 else 0) - 2 * (1 / (Fintype.card K : ℝ)) * centred a := by
    unfold centred
    split <;> nlinarith [sq_nonneg (1 / (Fintype.card K : ℝ))]
  refine (sum_le_sum (fun a _ => h a)).trans ?_
  rw [sum_sub_distrib, ← mul_sum, centred_sum]
  simp

private theorem centred_moment (K : Type*) [Fintype K] [Zero K] [DecidableEq K]
    {r : ℕ} (hr : 0 < r) : |∑ a : K, centred a ^ r| ≤ 1 := by
  by_cases h : r = 1
  · simp [h, centred_sum]
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hp : 1 / (Fintype.card K : ℝ) ≤ 1 := by
    simpa using one_div_le_one_div_of_le zero_lt_one hq
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (centred_square K))
  intro a _
  have ha : |centred a| ≤ 1 := by
    have h0 : 0 ≤ 1 / (Fintype.card K : ℝ) := by positivity
    unfold centred
    rw [abs_le]
    split <;> constructor <;> linarith
  rw [abs_pow, ← sq_abs]
  exact pow_le_pow_of_le_one (abs_nonneg _) ha (by omega)

variable [Fintype Ω] {χ : Ω → Finset X → K}

omit [Zero K] in
private theorem uniform_product (hu : uniformPairs χ) {E : Finset (Finset X)}
    (hs : E.card ≤ 16) (hp : ∀ e ∈ E, e.card = 2) (F : E → K → ℝ) :
    average (fun ω => ∏ e : E, F e (χ ω e.val)) =
      (∏ e : E, ∑ a : K, F e a) / (Fintype.card K : ℝ)^E.card := by
  classical
  let g (ω : Ω) (e : E) := χ ω e.val
  let W (a : E → K) := ∏ e : E, F e (a e)
  change (∑ ω, W (g ω)) / (Fintype.card Ω : ℝ) = _
  rw [← Fintype.sum_fiberwise' g W, sum_div, Fintype.prod_sum, sum_div]
  refine sum_congr rfl fun a _ => ?_
  have ha := hu E hs hp a
  have he : {ω | ∀ e : E, χ ω e.val = a e} = {ω | g ω = a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, funext_iff, g]
  rw [Clean.prob, he, ← Nat.card_coe_set_eq] at ha
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm _ (W a), mul_div_assoc,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (congrArg (W a * ·) ha).trans (mul_one_div (W a) _)

variable [DecidableEq X]

private def visits (f : Fin 16 → X) (e : Finset X) : ℕ :=
  (univ.filter fun i => step f i = e).card

private theorem average_walk (hu : uniformPairs χ) (f : Fin 16 → X) :
    average (fun ω => weight (centre (χ ω)) f) =
      if ∀ i, f i ≠ f (i+1) then
        (∏ e : support f, ∑ a : K, centred a ^ visits f e.val) /
          (Fintype.card K : ℝ)^(support f).card
      else 0 := by
  split
  · rename_i hn
    have hs : (support f).card ≤ 16 :=
      card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
    have hp : ∀ e ∈ support f, e.card = 2 := by
      intro e he
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      exact card_pair (hn i)
    rw [← uniform_product hu hs hp (fun e a => centred a ^ visits f e.val)]
    refine congrArg (average (Ω := Ω)) ?_
    funext ω
    calc
      _ = ∏ i, centred (χ ω (step f i)) := by
        refine prod_congr rfl fun i _ => ?_
        simp only [centre, Matrix.of_apply, ite_eq_right (hn i), centred, step]
        rfl
      _ = _ := by
        rw [prod_comp (s := univ) (fun e => centred (χ ω e)) (step f)]
        exact (prod_coe_sort (support f) (fun e => centred (χ ω e) ^ visits f e)).symm
  · rename_i h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hz (ω : Ω) : weight (centre (χ ω)) f = 0 := by
      refine prod_eq_zero (mem_univ i) ?_
      simp only [centre, Matrix.of_apply, ite_eq_left hi]
    simp [average, hz]

theorem single_zero (hu : uniformPairs χ) {f : Fin 16 → X} (hf : ¬ paired f) :
    average (fun ω => weight (centre (χ ω)) f) = 0 := by
  rw [average_walk hu]
  split
  · unfold paired at hf
    push Not at hf
    obtain ⟨i, hi⟩ := hf
    let e : support f := ⟨step f i, mem_image_of_mem _ (mem_univ i)⟩
    have he : visits f e.val = 1 := by
      have h : (univ.filter fun j => step f j = e.val) = {i} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hj => by_contra fun hji => hi j (Ne.symm hji) hj.symm,
          fun hji => hji ▸ rfl⟩
      rw [visits, h, card_singleton]
    rw [prod_eq_zero (mem_univ e) (by simp only [he, pow_one, centred_sum]), zero_div]
  · rfl

theorem weight_average (hu : uniformPairs χ) (f : Fin 16 → X) :
    average (fun ω => weight (centre (χ ω)) f) ≤ 1 / (Fintype.card K : ℝ)^(support f).card := by
  rw [average_walk hu]
  split
  · apply div_le_div_of_nonneg_right _ (by positivity)
    refine (le_abs_self _).trans ?_
    rw [abs_prod]
    refine (prod_le_prod₀ (g := fun _ => 1) (fun _ _ => abs_nonneg _) ?_).trans_eq prod_const_one
    intro e _
    obtain ⟨i, hi, he⟩ := mem_image.mp e.property
    exact centred_moment K (card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, he⟩⟩)
  · positivity

end Thresholds.Off
