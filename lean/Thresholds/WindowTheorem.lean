import Thresholds.WindowUpper
import Thresholds.WindowLink
import Thresholds.WindowGraph
import Thresholds.MultiCentres

/-! The leading coefficient throughout the transition, with matched middle classes. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Multi

open Filter
variable {r a : ℕ} {u s : Fin (r+1) → ℕ} {ε : ℝ}

theorem window_upper (hu : 1 ≤ u 0) (hb : u 0 < s 0) (ha : s 0 < a)
    (hs : ∀ i, 0 < s i) (hm : tail u = tail s) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ n →
      ∀ H : App.Host n, ¬ App.containsCone H (Partite.complete s) t →
        (images u a H:ℝ)*aut u a ≤
          (1+ε)*Window.main (s 0) (u 0) a n t*(n:ℝ)^volume (tail u) a := by
  filter_upwards [Window.upper hu hb ha he] with n hn
  intro t ht htn H hf
  have hc : 0 ≤ (1+ε)*Window.main (s 0) (u 0) a n t := by
    unfold Window.main
    exact mul_nonneg (by positivity) (le_max_of_le_left (by positivity))
  rw [images_aut]
  refine middle_bound hc ht u s hs hm ?_ H ((zero_iff _ _ _).mpr hf)
  intro G hg
  rw [Window.graph_count]
  exact hn t htn (Fintype.card_fin n).le (Fintype.card_fin n)
    (Window.graph_sparse hg)

def window (u s : Fin (r+1) → ℕ) (a : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, s 0 ≤ t → t ≤ n →
    let M := Window.main (s 0) (u 0) a n t
    (∃ H : App.Host n, (∀ e, H e → e.card = r+2) ∧ ¬ App.containsCone H (Partite.complete s) t ∧
        (1-ε)*M*(n:ℝ)^volume (tail u) a ≤ (images u a H:ℝ)*aut u a) ∧
    ∀ H : App.Host n, ¬ App.containsCone H (Partite.complete s) t →
      (images u a H:ℝ)*aut u a ≤ (1+ε)*M*(n:ℝ)^volume (tail u) a

theorem matched_window (hu : 1 ≤ u 0) (hb : u 0 < s 0) (ha : s 0 < a)
    (hs : ∀ i, s 0 ≤ s i) (hm : tail u = tail s) : window u s a := by
  have hs0 : 0 < s 0 := by omega
  have hpos : ∀ i, 0 < s i := fun i => hs0.trans_le (hs i)
  have hprod : 0 < ∏ i, tail s i := Finset.prod_pos fun i _ => hpos i.succ
  have hS : 2 ≤ ∏ i, s i := by
    rw [Fin.prod_univ_succ]
    exact (show 2 ≤ s 0 by omega).trans (Nat.le_mul_of_pos_right _ hprod)
  have hp : penalty (tail u) (tail s) a = a := by
    rw [hm,penalty,product,Nat.cast_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hprod.ne')]
  have heq : penalty u s a = (a:ℝ)*u 0/s 0 := by rw [penalty_step a hs0,hp]
  have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr (by omega)
  let γ := 1-(s 0:ℝ)/a
  have hg : 0 < γ := sub_pos.mpr ((div_lt_one ha').mpr (by exact_mod_cast ha))
  have hp' : (1-γ)*penalty (tail u) (tail s) a = s 0 := by
    rw [hp,show 1-γ = (s 0:ℝ)/a from sub_sub_cancel _ _,div_mul_cancel₀ _ ha'.ne']
  intro ε he
  filter_upwards [transition_lower hpos hs hS hb hg hp' he,
    window_upper hu hb ha hpos hm he] with n hl hh
  intro t ht htn
  have hlo := hl t ht htn
  rw [heq] at hlo
  exact ⟨hlo,hh t (hs0.trans_le ht) htn⟩

end Thresholds.Multi

