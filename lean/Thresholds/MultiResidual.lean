import Thresholds.MultiCentres
import Thresholds.MultiSparseMoment
import Thresholds.MultiEnvelope

/-! An upper estimate for the term left after peeling the first pair. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Multi

open Filter Real
variable {r a t n : ℕ} {β γ ε : ℝ} {u s : Fin (r+1) → ℕ}

private theorem residual_power {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x)
    (he : 0 < ε) (hy : 0 ≤ y) (hl : y ≤ max x (min 1 (ε/(1+ε)))) :
    (1+ε)*y^p ≤ (1+ε)*x^p + ε := by
  rcases le_max_iff.mp hl with h | h
  · exact (mul_le_mul_of_nonneg_left (rpow_le_rpow hy h (by linarith))
      (by positivity : 0 ≤ 1+ε)).trans (le_add_of_nonneg_right he.le)
  · have hk := rpow_le_self_of_le_one hy (le_min_iff.mp h).1 hp
    have hb := (le_div_iff₀ (by positivity : 0 < 1+ε)).mp (hk.trans (le_min_iff.mp h).2)
    rw [mul_comm]
    exact hb.trans (le_add_of_nonneg_left (by positivity))

theorem residual (hs : ∀ i, 0 < s i) (hβ : 0 ≤ β) (hb : β < γ) (hg : γ < 1)
    (hp : (1-γ)*penalty (tail u) (tail s) a = s 0)
    (had : admissible (tail u) (tail s) a β) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ n →
      ∀ H : App.Host n, ¬ App.containsCone H (Partite.complete s) t →
      (count (extend (box (tail u) a) (s 0)) H:ℝ) ≤
        ((1+ε)*((t:ℝ)/(n:ℝ)^γ)^penalty (tail u) (tail s) a + ε) *
        (n:ℝ)^volume (tail u) a := by
  let p := penalty (tail u) (tail s) a
  let δ := min 1 (ε/(1+ε))
  have hp' : 1 ≤ p := by
    have h1 : (1:ℝ) ≤ s 0 := by exact_mod_cast (show 1 ≤ s 0 from hs 0)
    have hp0 : 0 ≤ p := by unfold p penalty; positivity
    change (1-γ)*p = s 0 at hp
    nlinarith only [hp,h1,mul_nonneg (hβ.trans hb.le) hp0]
  have hs' : ∀ i, 0 < tail s i := fun i => hs i.succ
  obtain ⟨R,hR,hc⟩ := sharp_count _ _ _ hs' had.le he
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [cutoff hβ hb hg (by positivity : 0 < max 1 R) hd,eventually_gt_atTop 0]
    with n hn hn'
  obtain ⟨k,_,hkn,hk,hk'⟩ := hn
  intro t ht htn H hf
  let y : ℝ := max (t:ℝ) (k:ℝ)
  have hy : 0 < y := by unfold y; positivity
  have hly : max 1 R * (n:ℝ)^β ≤ y := hk.trans (le_max_right _ _)
  have hny : y ≤ n := max_le (by exact_mod_cast htn) (by exact_mod_cast hkn)
  have hr := room_mono (had.room hs' hn' hβ (le_max_left _ _) hly hny) (le_max_right _ _)
  have hf' : count (box s t) H = 0 := (zero_iff _ _ _).mpr hf
  rw [peel] at hf'
  have hfa : (((t-1).descFactorial a:ℕ):ℝ) ≤ y^a := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (le_max_left (t:ℝ) (k:ℝ)) a)
    exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le t 1) a)
  have hl := link_bound hs' ht (C := (1+ε)*y^p) (by positivity) (hc hn' ht hy hfa hr) hn' hf'
  refine hl.trans ?_
  have hbd : y/(n:ℝ)^γ ≤ max ((t:ℝ)/(n:ℝ)^γ) δ := by
    unfold y
    rw [← max_div_div_right (by positivity : (0:ℝ) ≤ (n:ℝ)^γ)]
    exact max_le_max le_rfl ((div_le_iff₀ (by positivity)).mpr hk')
  rw [mul_assoc,show p = penalty (tail u) (tail s) a from rfl,tail_scale hn' hy hp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (residual_power hp' (by positivity) he (by positivity) hbd)
    (by positivity)


theorem transition_upper (hs : ∀ i, 0 < s i) (hu : 0 < u 0) (ho : u 0 < s 0)
    (hβ : 0 ≤ β) (hb : β < γ) (hg : γ < 1)
    (hp : (1-γ)*penalty (tail u) (tail s) a = s 0)
    (had : admissible (tail u) (tail s) a β) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ n →
      ∀ H : App.Host n, ¬ App.containsCone H (Partite.complete s) t →
      ∀ k : ℕ, s 0-1 ≤ k →
        (images u a H:ℝ) * aut u a ≤ (1+ε) *
          (intercept (s 0) (u 0) k + slope (s 0) (u 0) k *
            ((t:ℝ)/(n:ℝ)^γ)^penalty (tail u) (tail s) a) * (n:ℝ)^volume (tail u) a := by
  filter_upwards [residual hs hβ hb hg hp had he] with n hn
  intro t ht ht' H hf k hk
  have hc := hn t ht ht' H hf
  rw [images_aut,peel,degree_count]
  rw [degree_count] at hc
  have hcard : Fintype.card (V (tail u) a ↪ Fin n) ≤ n^volume (tail u) a := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,← Nat.card_eq_fintype_card,vertices]
    exact Nat.descFactorial_le_pow _ _
  refine (envelope hu ho hk hcard _).trans ?_
  rw [Nat.cast_pow]
  have hslope := slope_bounds hu ho hk
  have hi := (centre_ge ho).trans (intercept_ge hu ho hk)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hslope.1)).trans ?_
  rw [← mul_assoc (slope _ _ _),← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left (hslope.2.trans hi) he.le]

end Thresholds.Multi

