import Thresholds.MultiStarAvoid
import Thresholds.MultiStarCount
import Thresholds.MultiStarLimit
import Thresholds.MultiCutoff
import Thresholds.MultiTransitionScale

/-! A lower bound from a fixed hitting set, for every sufficiently large order. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Multi

open Filter Real

variable {r n t a : ℕ} {u s : Fin (r+1) → ℕ} {ε β γ : ℝ}

theorem images_aut {m : ℕ} (u : Fin m → ℕ) (a : ℕ) (H : App.Host n) :
    (images u a H:ℝ) * aut u a = (count (box u a) H:ℝ) := by
  rw [images,aut,← Nat.cast_mul,App.copies_mul,labelled_count]

def centre (u s : Fin (r+1) → ℕ) : ℝ := ((s 0-1).descFactorial (u 0):ℝ)

theorem centre_ge (hb : u 0 < s 0) : 1 ≤ centre u s := by
  have hc : 0 < (s 0-1).descFactorial (u 0) := Nat.descFactorial_pos.mpr (by omega)
  unfold centre
  exact_mod_cast (show 1 ≤ (s 0-1).descFactorial (u 0) from hc)

theorem centre_lower (hs : 0 < s 0) (hm : ∀ i, s 0 ≤ s i)
    (u : Fin (r+1) → ℕ) (a : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, s 0 ≤ t →
      ∃ H : App.Host n, (∀ e, H e → e.card = r+2) ∧ ¬ App.containsCone H (Partite.complete s) t ∧
        (1-ε)*centre u s*(n:ℝ)^volume (tail u) a ≤ (images u a H:ℝ) * aut u a := by
  let k := s 0-1
  filter_upwards [shifted_factorial (volume (tail u) a) k he,eventually_ge_atTop k] with n hn hk
  intro t ht
  refine ⟨star n k (r+2),fun _ h => h.1,star_free (fun i => ?_) ?_ n,?_⟩
  · exact (show k < s 0 by unfold k; omega).trans_le (hm i)
  · unfold k
    omega
  rw [images_aut]
  refine le_trans ?_ (Nat.cast_le.mpr (star_count hk u a))
  rw [Nat.cast_mul,mul_comm (1-ε),mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (by unfold centre; positivity)


theorem transition_lower (hs : ∀ i, 0 < s i) (hm : ∀ i, s 0 ≤ s i)
    (hS : 2 ≤ ∏ i, s i) (hb : u 0 < s 0) (hγ : 0 < γ)
    (hp : (1-γ)*penalty (tail u) (tail s) a = s 0) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, s 0 ≤ t → t ≤ n →
      ∃ H : App.Host n, (∀ e, H e → e.card = r+2) ∧ ¬ App.containsCone H (Partite.complete s) t ∧
        (1-ε) * max (centre u s) (((t:ℝ)/(n:ℝ)^γ)^penalty u s a) * (n:ℝ)^volume (tail u) a ≤
          (images u a H:ℝ) * aut u a := by
  obtain ⟨A,hA,hN⟩ := sharp_lower (by omega) hS rfl u a he
  filter_upwards [hN,log_power hγ hA,centre_lower (hs 0) hm u a he,eventually_gt_atTop 0]
    with n hn hl hc hn'
  intro t ht htn
  rcases le_or_gt (((t:ℝ)/(n:ℝ)^γ)^penalty u s a) (centre u s) with h | h
  · rw [max_eq_left h]
    exact hc t ht
  have htn' : (n:ℝ)^γ ≤ t := by
    by_contra! hj
    have hd := (div_le_one (by positivity : (0:ℝ) < (n:ℝ)^γ)).mpr hj.le
    exact h.not_ge ((rpow_le_one (by positivity) hd
      (by unfold penalty; positivity)).trans (centre_ge hb))
  have htp := (hs 0).trans_le ht
  obtain ⟨G,hG,hf,hb'⟩ := hn t htp htn (hl.trans htn')
  refine ⟨G,hG,hf,?_⟩
  rw [max_eq_right h.le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hb' (aut_pos u a).le)
  rw [mul_right_comm _ _ (aut u a),mul_right_comm _ _ (aut u a),
    div_mul_cancel₀ _ (aut_pos u a).ne', exponent, penalty_step a (hs 0),
    volume_step,Nat.cast_add, mul_assoc (1-ε),mul_assoc (1-ε)]
  exact congrArg ((1-ε)*·) (transition_scale (hs 0) hn' (by positivity : (0:ℝ)<t) hp).symm

end Thresholds.Multi

