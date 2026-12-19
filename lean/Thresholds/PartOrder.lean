import Thresholds.PartCount

/-! A smaller sufficient class bound for the matching estimates. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Multi

open Filter

variable {r S J t a : ℕ} {u s : Fin r → ℕ}

theorem partite_order (hr : 0 < r) (hs : ∀ i, 0 < s i)
    (hS : 2 ≤ S) (hprod : ∏ i, s i = S) (hle : ∀ i, s i ≤ J) (hJ : J ≤ S)
    (h : allowed u s a) (ht : Partite.level (r+1) S J < t) : order u s a t := by
  by_cases hb : 32 ≤ S ∧ extensionRows (r+1) S ≤ 2*S
  · have hj : 1 ≤ J := (hs ⟨0,hr⟩).trans_le (hle _)
    have he : (box u a).card ≤ S^2 := by
      rw [box_edges,← hprod]
      exact allowed_size hr hs h
    have ha : (0:ℝ) < App.automorphisms (labelled (box u a)) :=
      Nat.cast_pos.mpr (App.automorphisms_pos _)
    let c := ((r:ℝ)+1)^(-exponent u s a) / (App.automorphisms (labelled (box u a)):ℝ)
    have hc : 0 < c := by unfold c; positivity
    have hh := Partite.partite_counting (by omega) hb.1 hj hJ hb.2 (Partite.box_partite u a) he
      (h := 1) (by decide) (t := t) (by simpa) (half_pos hc)
    refine combine hs (by omega) h (sub_pos.mpr (half_lt_self hc)) ?_
    filter_upwards [hh] with n hn
    obtain ⟨H,hH,hf,hl⟩ := hn
    have hco := Partite.complete_bounded hs hle
    rw [Fintype.card_fin] at hco
    refine ⟨H,hH,hf _ ((Partite.complete_card s).trans hprod)
      (fun _ hx => (Partite.complete_uniform s _ hx).trans (Fintype.card_fin _)) hco,?_⟩
    have hE : (Nat.card (V u a):ℝ) - ((box u a).card:ℝ)/S = exponent u s a := by
      rw [vertices,box_edges,exponent,penalty,hprod]
    simp only [hE,Nat.cast_add,Nat.cast_one,one_pow,one_mul] at hl
    exact hl
  · rw [Partite.level,ite_eq_right hb] at ht
    exact box_order hr hs hS hprod h ht

end Thresholds.Multi

