import Thresholds.MultiResidual
import Thresholds.MultiAut

/-! A discrete upper envelope and the star asymptotic below the threshold. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Multi

open Real Filter
variable {r a n t : ℕ} {β γ ε : ℝ} {u s : Fin (r+1) → ℕ}

def transition (u s : Fin (r+1) → ℕ) (a : ℕ) (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, s 0 ≤ t → t ≤ n →
    let x := (t:ℝ)/(n:ℝ)^γ
    (∃ H : App.Host n, (∀ e, H e → e.card = r+2) ∧ ¬ App.containsCone H (Partite.complete s) t ∧
      (1-ε)*max (centre u s) (x^penalty u s a)*(n:ℝ)^volume (tail u) a ≤
        (images u a H:ℝ) * aut u a) ∧
    ∀ H : App.Host n, ¬ App.containsCone H (Partite.complete s) t →
      ∀ k : ℕ, s 0-1 ≤ k →
        (images u a H:ℝ) * aut u a ≤ (1+ε) *
          (intercept (s 0) (u 0) k + slope (s 0) (u 0) k * x^penalty (tail u) (tail s) a) *
          (n:ℝ)^volume (tail u) a

theorem critical (hs : ∀ i, 0 < s i) (hm : ∀ i, s 0 ≤ s i) (hS : 2 ≤ ∏ i, s i)
    (hu : 0 < u 0) (ho : u 0 < s 0) (hβ : 0 ≤ β) (hb : β < γ) (hg : γ < 1)
    (hp : (1-γ)*penalty (tail u) (tail s) a = s 0)
    (had : admissible (tail u) (tail s) a β) : transition u s a γ := by
  intro ε he
  filter_upwards [transition_lower hs hm hS ho (hβ.trans_lt hb) hp he,
    transition_upper hs hu ho hβ hb hg hp had he] with n hl hh
  intro t ht htn
  exact ⟨hl t ht htn,hh t ((hs 0).trans_le ht) htn⟩

def starSharp (u s : Fin (r+1) → ℕ) (a n t : ℕ) (ε : ℝ) : Prop :=
  (∃ H : App.Host n, (∀ e, H e → e.card = r+2) ∧ ¬ App.containsCone H (Partite.complete s) t ∧
    (1-ε)*centre u s*(n:ℝ)^volume (tail u) a ≤ (images u a H:ℝ)*aut u a) ∧
  ∀ H : App.Host n, ¬ App.containsCone H (Partite.complete s) t →
    (images u a H:ℝ)*aut u a ≤ (1+ε)*centre u s*(n:ℝ)^volume (tail u) a


theorem below (h : transition u s a γ) (hu : 0 < u 0) (ho : u 0 < s 0)
    (hp : 1 ≤ penalty (tail u) (tail s) a) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, s 0 ≤ t → t ≤ n →
      (t:ℝ) ≤ δ*(n:ℝ)^γ → starSharp u s a n t ε := by
  let δ := min (ε/4) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hde : δ ≤ ε/4 := min_le_left _ _
  refine ⟨δ,hd,?_⟩
  filter_upwards [h δ hd,eventually_gt_atTop 0] with n hn hn'
  intro t ht htn hx
  obtain ⟨⟨G,hG,hf,hc⟩,hv⟩ := hn t ht htn
  refine ⟨⟨G,hG,hf,le_trans ?_ hc⟩,?_⟩
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (by linarith) (le_max_left _ _)
      (by unfold centre; positivity) (by linarith)
  intro H hH
  refine (hv H hH (s 0-1) le_rfl).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hi : intercept (s 0) (u 0) (s 0-1) = centre u s := by
    have hz := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : s 0-1 < s 0)
    simp [intercept,hz,centre]
  rw [hi]
  have hz := (div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^γ)).mpr hx
  have hw := (rpow_le_self_of_le_one (by positivity) (hz.trans hd1) hp).trans hz
  have hh := (mul_le_of_le_one_left (by positivity : (0:ℝ) ≤
    ((t:ℝ)/(n:ℝ)^γ)^(penalty (tail u) (tail s) a)) (slope_bounds hu ho le_rfl).2).trans hw
  calc
    _ ≤ (1+δ)*(centre u s + δ) := mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
    _ ≤ _ := by
      have hc' := centre_ge ho
      nlinarith only [hde,mul_le_mul_of_nonneg_right hd1 hd.le,
        mul_nonneg (sub_nonneg.mpr (show δ ≤ ε by linarith)) (sub_nonneg.mpr hc')]

end Thresholds.Multi

