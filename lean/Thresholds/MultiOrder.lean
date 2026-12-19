import Thresholds.MultiInduction
import Thresholds.AppConsequences

/-! Matching orders for complete multipartite patterns. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Multi

open Filter

variable {r n a t S : ℕ} {u s : Fin r → ℕ}

/-- The local penalty test implies the required quadratic edge bound. -/
theorem allowed_size (hr : 0 < r) (hs : ∀ i, 0 < s i) (h : allowed u s a) :
    product u a ≤ (∏ i, s i)^2 := by
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨hu,hp,_⟩ := h
    have hh : 0 < ∏ i, tail s i := Finset.prod_pos (fun (i : Fin r) _ => hs i.succ)
    have hE : product u a = u 0 * product (tail u) a := by
      rw [product,product,Fin.prod_univ_succ,mul_assoc]
      rfl
    rw [hE,Fin.prod_univ_succ,sq]
    exact Nat.mul_le_mul (hu.trans (Nat.le_mul_of_pos_right _ hh)) hp

def exponent (u s : Fin r → ℕ) (a : ℕ) : ℝ :=
  (volume u a:ℝ) - penalty u s a

def images (u : Fin r → ℕ) (a : ℕ) (H : App.Host n) :=
  App.copies (labelled (box u a)) H

theorem upper (hs : ∀ i, 0 < s i) (ht : 0 < t) (h : allowed u s a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ H : App.Host n,
      ¬ App.containsCone H (Partite.complete s) t →
      (images u a H:ℝ) ≤ C * (n:ℝ)^exponent u s a := by
  obtain ⟨C,hC,hb⟩ := inductive_bound u s a t hs ht h
  refine ⟨C,hC,?_⟩
  intro n hn H hf
  have hl : images u a H ≤ count (box u a) H := by
    rw [← labelled_count]
    exact Nat.div_le_self _ _
  exact (Nat.cast_le.mpr hl).trans (hb hn H ((zero_iff _ _ _).mpr hf))

theorem lower (hr : 0 < r) (hS : 2 ≤ S) (hprod : ∏ i, s i = S)
    (hE : product u a ≤ 4*S^2) (ht : Colour.level (r+1) S < t)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ H : App.Host n, (∀ e, H e → e.card = r+1) ∧
      ¬ App.containsCone H (Partite.complete s) t ∧
      (1/(App.automorphisms (labelled (box u a)):ℝ)-ε)*(n:ℝ)^exponent u s a ≤
        (images u a H:ℝ) := by
  have h := App.four_squares (by omega) hS ht (labelled (box u a))
    (labelled_uniform (box_uniform _ _)) (by rwa [labelled_card,box_edges]) he
  filter_upwards [h] with n hn
  obtain ⟨H,hH,hf,hc⟩ := hn
  refine ⟨H,hH, App.excludes_cone hf _ ((Partite.complete_card s).trans hprod)
    (fun _ hx => (Partite.complete_uniform s _ hx).trans (Fintype.card_fin _)), ?_⟩
  unfold images exponent penalty
  rw [hprod]
  simp only [labelled_card,box_edges,vertices] at hc
  exact hc


def order (u s : Fin r → ℕ) (a t : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (∃ H : App.Host n, (∀ e, H e → e.card = r+1) ∧ ¬ App.containsCone H (Partite.complete s) t ∧
      c*(n:ℝ)^exponent u s a ≤ (images u a H:ℝ)) ∧
    ∀ H : App.Host n, ¬ App.containsCone H (Partite.complete s) t →
      (images u a H:ℝ) ≤ C*(n:ℝ)^exponent u s a

theorem combine {c : ℝ} (hs : ∀ i, 0 < s i) (ht : 0 < t) (h : allowed u s a)
    (hc : 0 < c) (hl : ∀ᶠ n : ℕ in atTop,
      ∃ H : App.Host n, (∀ e, H e → e.card = r+1) ∧ ¬ App.containsCone H (Partite.complete s) t ∧
        c*(n:ℝ)^exponent u s a ≤ (images u a H:ℝ)) : order u s a t := by
  obtain ⟨C,hC,hu⟩ := upper hs ht h
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hl,eventually_gt_atTop 0] with n hn hpos
  exact ⟨hn,hu hpos⟩

theorem box_order (hr : 0 < r) (hs : ∀ i, 0 < s i)
    (hS : 2 ≤ S) (hprod : ∏ i, s i = S)
    (h : allowed u s a) (ht : Colour.level (r+1) S < t) : order u s a t := by
  have hA : 0 < 1/(App.automorphisms (labelled (box u a)):ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (App.automorphisms_pos _))
  have hE : product u a ≤ 4*S^2 := by
    have := allowed_size hr hs h
    rw [hprod] at this
    omega
  exact combine hs (by omega) h (sub_pos.mpr (half_lt_self hA))
    (lower hr hS hprod hE ht (half_pos hA))

/-- In the application of Section 7 the first part may have size equal to
the smallest matched forbidden part. The other pairs need not be sorted. -/
theorem matched_order (hr : 0 < r) (hs : ∀ i, 0 < s i) (hS : 2 ≤ S)
    (hprod : ∏ i, s i = S) (hu : ∀ i, u i ≤ s i) (ha : ∀ i, a ≤ s i)
    (ht : Colour.level (r+1) S < t) : order u s a t :=
  box_order hr hs hS hprod (allowed_of_match hu ha) ht

end Thresholds.Multi

