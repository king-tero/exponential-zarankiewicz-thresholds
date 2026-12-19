import Thresholds.MultiSharp
import Thresholds.MultiUniform
import Thresholds.AppRandom

/-! Matching leading coefficients with a variable last part. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Multi

open Real Filter
variable {r S n a t : ℕ} {u s : Fin r → ℕ} {ε γ : ℝ}

def aut (u : Fin r → ℕ) (a : ℕ) : ℝ := App.automorphisms (labelled (box u a))

theorem aut_pos (u : Fin r → ℕ) (a : ℕ) : 0 < aut u a :=
  Nat.cast_pos.mpr (App.automorphisms_pos _)

theorem sharp_upper (hs : ∀ i, 0 < s i) (hγ : 0 ≤ γ) (h : admissible u s a γ) (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {n t : ℕ}, 0 < n → t ≤ n → R * (n:ℝ)^γ ≤ t →
      ∀ H : App.Host n, ¬ App.containsCone H (Partite.complete s) t →
        (images u a H:ℝ) ≤ (1+ε)/aut u a * (t:ℝ)^penalty u s a * (n:ℝ)^exponent u s a := by
  obtain ⟨R,hR,hb⟩ := sharp_count u s a hs h.le he
  refine ⟨max 1 R,le_max_left _ _,?_⟩
  intro n t hn ht htn H hf
  have ht' : (0:ℝ) < t := lt_of_lt_of_le (by positivity) htn
  have hr := room_mono (h.room hs hn hγ (le_max_left _ _) htn (by exact_mod_cast ht))
    (le_max_right _ _)
  have hy : (((t-1).descFactorial a:ℕ):ℝ) ≤ (t:ℝ)^a := by
    exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le t 1) a)
  have ha := aut_pos u a
  have hcount := hb hn (by exact_mod_cast ht') ht' hy hr H ((zero_iff _ _ _).mpr hf)
  have him : (images u a H:ℝ) * aut u a = (count (box u a) H:ℝ) := by
    rw [images,aut,← Nat.cast_mul,App.copies_mul,labelled_count]
  rw [← mul_le_mul_iff_left₀ ha,him,mul_right_comm _ _ (aut u a),mul_right_comm _ _ (aut u a),
    div_mul_cancel₀ _ ha.ne']
  exact hcount

theorem sharp_lower (hr : 0 < r) (hS : 2 ≤ S) (hprod : ∏ i, s i = S)
    (u : Fin r → ℕ) (a : ℕ) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ n → A * log n ≤ t →
      ∃ H : App.Host n, (∀ e, H e → e.card = r+1) ∧ ¬ App.containsCone H (Partite.complete s) t ∧
        (1-ε)/aut u a*(t:ℝ)^penalty u s a*(n:ℝ)^exponent u s a ≤ (images u a H:ℝ) := by
  obtain ⟨A,hA,hT⟩ := App.random_lower (by omega) hS (labelled (box u a))
    (labelled_uniform (box_uniform _ _)) he
  refine ⟨A,hA,?_⟩
  filter_upwards [hT] with n hn
  intro t ht htn hlog
  obtain ⟨H,hH,hf,hc⟩ := hn t ht htn hlog
  refine ⟨H,hH, App.excludes_cone hf _ ((Partite.complete_card s).trans hprod)
    (fun _ hx => (Partite.complete_uniform s _ hx).trans (Fintype.card_fin _)), ?_⟩
  unfold images exponent penalty
  rw [hprod]
  simp only [labelled_card,box_edges,vertices] at hc
  exact hc


def sharp (u s : Fin r → ℕ) (a n t : ℕ) (ε : ℝ) : Prop :=
  (∃ H : App.Host n, (∀ e, H e → e.card = r+1) ∧ ¬ App.containsCone H (Partite.complete s) t ∧
    (1-ε)/aut u a*(t:ℝ)^penalty u s a*(n:ℝ)^exponent u s a ≤ (images u a H:ℝ)) ∧
  ∀ H : App.Host n, ¬ App.containsCone H (Partite.complete s) t →
    (images u a H:ℝ) ≤ (1+ε)/aut u a*(t:ℝ)^penalty u s a*(n:ℝ)^exponent u s a

theorem leading (hr : 0 < r) (hs : ∀ i, 0 < s i) (hS : 2 ≤ ∏ i, s i)
    (hγ : 0 ≤ γ) (h : admissible u s a γ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, t ≤ n →
      C * max (log n) ((n:ℝ)^γ) ≤ t → sharp u s a n t ε := by
  obtain ⟨R,hR,hb⟩ := sharp_upper hs hγ h he
  obtain ⟨A,hA,hl⟩ := sharp_lower hr hS rfl u a he
  refine ⟨max A R,hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hl,eventually_gt_atTop 0] with n hn hpos
  intro t ht hc
  have hlog := log_nonneg (by exact_mod_cast (show 1 ≤ n from hpos) : (1:ℝ) ≤ n)
  have hr' : 0 < R := zero_lt_one.trans_le hR
  have hlo : A * log n ≤ t :=
    (mul_le_mul (le_max_left _ _) (le_max_left _ _) hlog (by positivity)).trans hc
  have hrn : R * (n:ℝ)^γ ≤ t :=
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) (by positivity)).trans hc
  have ht' : (0:ℝ) < t := lt_of_lt_of_le (by positivity) hrn
  exact ⟨hn t (by exact_mod_cast ht') ht hlo,hb hpos ht hrn⟩

theorem logarithmic (hr : 0 < r) (hs : ∀ i, 0 < s i) (hS : 2 ≤ ∏ i, s i)
    (h : allowed u s a) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, t ≤ n → C * log n ≤ t → sharp u s a n t ε := by
  obtain ⟨C,hC,hb⟩ := leading hr hs hS le_rfl (admissible_zero hs h) he
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with n hn hlog
  simpa only [rpow_zero,max_eq_left (show 1 ≤ log n from hlog)] using hn

end Thresholds.Multi

