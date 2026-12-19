import Thresholds.PartOrder
import Thresholds.AppGrowing

/-! The order of a complete multipartite count, uniformly in the last forbidden size. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.App

theorem cone_mono {n t k : ℕ} {X : Type*} {G : Host n} {F : Finset (Finset X)}
    (h : containsCone G F t) (hk : k ≤ t) : containsCone G F k := by
  obtain ⟨f,hf⟩ := h
  let g := (Function.Embedding.refl X).sumMap (Fin.castLEEmb hk)
  exact ⟨g.trans f,fun e he j => hf e he (Fin.castLEEmb hk j)⟩

end Thresholds.App

namespace Thresholds.Multi

open Filter

variable {r S J t a n : ℕ} {u s : Fin r → ℕ}

theorem upper_uniform (hs : ∀ i, 0 < s i) (h : allowed u s a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n t : ℕ}, 0 < n → 0 < t → ∀ H : App.Host n,
      ¬ App.containsCone H (Partite.complete s) t →
      (images u a H:ℝ) ≤ C * (t:ℝ)^penalty u s a * (n:ℝ)^exponent u s a := by
  obtain ⟨C,hC,hb⟩ := inductive_uniform u s a hs h
  refine ⟨C,hC,?_⟩
  intro n t hn ht H hf
  have hl : images u a H ≤ count (box u a) H := by
    rw [← labelled_count]
    exact Nat.div_le_self _ _
  exact (Nat.cast_le.mpr hl).trans (hb hn ht H ((zero_iff _ _ _).mpr hf))

theorem growing_box (hr : 0 < r) (hS : 2 ≤ S) (hprod : ∏ i, s i = S) (u : Fin r → ℕ) (a : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, T ≤ t → t ≤ n →
      ∃ H : App.Host n, (∀ e, H e → e.card = r+1) ∧ ¬ App.containsCone H (Partite.complete s) t ∧
        c*(t:ℝ)^penalty u s a*(n:ℝ)^exponent u s a ≤ (images u a H:ℝ) := by
  obtain ⟨c,hc,T,hT⟩ := App.growing_lower (by omega) hS (labelled (box u a))
    (labelled_uniform (box_uniform _ _))
  refine ⟨c,hc,T,?_⟩
  filter_upwards [hT] with n hn
  intro t ht htn
  obtain ⟨H,hH,hf,hc'⟩ := hn t ht htn
  refine ⟨H,hH, App.excludes_cone hf _ ((Partite.complete_card s).trans hprod)
    (fun _ hx => (Partite.complete_uniform s _ hx).trans (Fintype.card_fin _)), ?_⟩
  unfold images exponent penalty
  rw [hprod]
  simp only [labelled_card,box_edges,vertices] at hc'
  exact hc'

def uniform (u s : Fin r → ℕ) (a L : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, L < t → t ≤ n →
    (∃ H : App.Host n, (∀ e, H e → e.card = r+1) ∧ ¬ App.containsCone H (Partite.complete s) t ∧
      c*(t:ℝ)^penalty u s a*(n:ℝ)^exponent u s a ≤ (images u a H:ℝ)) ∧
    ∀ H : App.Host n, ¬ App.containsCone H (Partite.complete s) t →
      (images u a H:ℝ) ≤ C*(t:ℝ)^penalty u s a*(n:ℝ)^exponent u s a


theorem uniform_of_first {L : ℕ} (hr : 0 < r) (hs : ∀ i, 0 < s i)
    (hS : 2 ≤ S) (hprod : ∏ i, s i = S) (h : allowed u s a)
    (hb : order u s a (L+1)) : uniform u s a L := by
  obtain ⟨b,_,hpos,_,hsmall⟩ := hb
  obtain ⟨c,hc,T,hbig⟩ := growing_box hr hS hprod u a
  obtain ⟨C,hC,hu⟩ := upper_uniform hs h
  let p := penalty u s a
  let r₀ := b/((T:ℝ)+1)^p
  have hp : 0 ≤ p := by unfold p penalty; positivity
  have h₀ : 0 < r₀ := by unfold r₀; positivity
  refine ⟨min c r₀,C,lt_min hc h₀,hC,?_⟩
  filter_upwards [hsmall,hbig,eventually_gt_atTop 0] with n hn hg hn'
  intro t ht htn
  refine ⟨?_,hu hn' (by omega)⟩
  by_cases ht' : T ≤ t
  · obtain ⟨H,hH,hf,hl⟩ := hg t ht' htn
    exact ⟨H,hH,hf,le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)) hl⟩
  · obtain ⟨H,hH,hf,hl⟩ := hn.1
    refine ⟨H,hH,fun hcon => hf (App.cone_mono hcon ht),le_trans ?_ hl⟩
    have hlt : (t:ℝ) ≤ T+1 := by exact_mod_cast (show t ≤ T+1 by omega)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow (by positivity) hlt hp)
      (by positivity) h₀.le).trans ?_
    exact le_of_eq (div_mul_cancel₀ _ (by positivity : ((T:ℝ)+1)^p ≠ 0))

theorem uniform_order (hr : 0 < r) (hs : ∀ i, 0 < s i)
    (hS : 2 ≤ S) (hprod : ∏ i, s i = S) (hle : ∀ i, s i ≤ J) (hJ : J ≤ S)
    (h : allowed u s a) : uniform u s a (Partite.level (r+1) S J) :=
  uniform_of_first hr hs hS hprod h (partite_order hr hs hS hprod hle hJ h (Nat.lt_succ_self _))

end Thresholds.Multi

