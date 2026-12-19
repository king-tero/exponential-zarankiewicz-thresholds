import Thresholds.AppNeighbourTail
import Thresholds.AppRandomPalette
import Thresholds.AppTailDecay
import Thresholds.AppCounting

/-! The counting lower bound with its leading coefficient in the logarithmic range. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Real Filter Thresholds.Clean

variable {d S v n t : ℕ} {ε : ℝ}

private theorem small_error {e : ℕ} (hs : 2 ≤ S) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 0 < t →
      (n:ℝ)^(-((e+1:ℕ):ℝ)) ≤ η * ((t:ℝ)/n)^((e:ℝ)/S) := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/η))]
    with n hn hη
  intro t ht
  have hv : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hdiv : (1:ℝ)/n ≤ η := (div_le_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ he).mp hη)
  have hs' : (1:ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
  calc
    _ = (1:ℝ)/n * (1/(n:ℝ))^(e:ℝ) := by
      rw [Nat.cast_add,Nat.cast_one,rpow_neg (by positivity),rpow_add (by positivity),rpow_one,
        one_div,inv_rpow (by positivity),mul_inv,mul_comm]
    _ ≤ _ := by
      refine mul_le_mul hdiv ?_ (by positivity) he.le
      refine (rpow_le_rpow_of_exponent_ge (by positivity) (one_div_le_one_div_of_le
        (by norm_num) hv |>.trans (by norm_num)) (div_le_self (by positivity) hs')).trans ?_
      exact rpow_le_rpow (by positivity) (by gcongr; exact_mod_cast (show 1 ≤ t from ht))
        (by positivity)

private theorem random_trial (hd : 2 ≤ d) (hs : 2 ≤ S)
    (J : Finset (Finset (Fin v))) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ n → A * log n ≤ t →
      ∃ G : Host n, avoids G d S t ∧
        (n.descFactorial v:ℝ) * ((1-ε) * ((t:ℝ)/n)^((J.card:ℝ)/S)) ≤ (injections J G:ℝ) := by
  obtain ⟨δ,hδ,hu,hp⟩ := random_palette J.card hs (half_pos he)
  let D := (d-1)*S
  let E := J.card+1
  obtain ⟨A,hA,hq⟩ := tail_decay hδ hu D E
  refine ⟨A,hA,?_⟩
  filter_upwards [small_error (e := J.card) hs (half_pos he),eventually_gt_atTop 1] with n hn h1
  intro t ht ht' hlog
  have hpos : 0 < n := by omega
  obtain ⟨q,hq',C,htest⟩ := hp ht ht'
  obtain ⟨hc,hl⟩ := htest
  have : NeZero q := ⟨hq'.ne'⟩
  let p := (C.ncard:ℝ)/q
  let bad := {g : Finset (Fin n) → Fin q | ¬ avoids (fun e => g e ∈ C) d S t}
  have hb : prob bad ≤ (n:ℝ)^(-(E:ℝ)) := by
    have h := avoids_tail (n := n) (S := S) (t := t) C hd hδ
    rw [Fintype.card_fin] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (hq hpos le_rfl (by positivity) hc hlog)
      (by positivity)).trans_eq ?_)
    rw [← rpow_natCast,← rpow_add (by positivity : (0:ℝ)<n),Nat.cast_add]
    congr 1
    unfold D
    ring
  have hr : (n:ℝ)^(-(E:ℝ)) < 1 :=
    rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h1) (by apply neg_neg_of_pos; unfold E; positivity)
  let good := fun f : Fin v ↪ Fin n =>
    {g : Finset (Fin n) → Fin q | ∀ e ∈ J, g (e.map f) ∈ C}
  have hg (f) : p^J.card ≤ prob (good f) := by
    simpa only [Fintype.card_fin,p] using (image_prob J f C).ge
  obtain ⟨g,hg',hm⟩ := many_events good bad hr hb hg
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin] at hm
  refine ⟨fun e => g e ∈ C,not_not.mp hg',le_trans ?_ hm⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold p E
  linarith only [hl,hn t ht]


theorem random_lower (hd : 2 ≤ d) (hs : 2 ≤ S)
    (J : Finset (Finset (Fin v))) (hJ : ∀ e ∈ J, e.card = d) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ n → A * log n ≤ t →
      ∃ G : Host n, (∀ e, G e → e.card = d) ∧ avoids G d S t ∧
        (1-ε) / (automorphisms J:ℝ) * (t:ℝ)^((J.card:ℝ)/S) *
          (n:ℝ)^((v:ℝ)-(J.card:ℝ)/S) ≤ (copies J G:ℝ) := by
  let η := min (ε/2) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : 0 ≤ 1-η := by linarith only [show η ≤ 1/2 from min_le_right _ _]
  have he' : 1-ε ≤ (1-η)^2 := by
    nlinarith only [sq_nonneg η, show η ≤ ε/2 from min_le_left _ _]
  obtain ⟨A,hA,hp⟩ := random_trial hd hs J hη
  refine ⟨A,hA,?_⟩
  filter_upwards [hp,descFactorial_lower v hη, eventually_gt_atTop 0] with n hn hc hn'
  intro t ht ht' hlog
  obtain ⟨G,hG,hl⟩ := hn t ht ht' hlog
  refine ⟨fun e => e.card = d ∧ G e,fun _ h => h.1,?_,?_⟩
  · intro E hi hu
    refine (Set.ncard_le_ncard ?_).trans_lt (hG E hi hu)
    exact fun _ h => ⟨h.1, fun i => (h.2 i).2⟩
  have ha : 0 < (automorphisms J:ℝ) := Nat.cast_pos.mpr (automorphisms_pos _)
  rw [restrict_copies J hJ, ← mul_le_mul_iff_left₀ ha, ← Nat.cast_mul, copies_mul,
    mul_right_comm _ _ (automorphisms J:ℝ),mul_right_comm _ _ (automorphisms J:ℝ),
    div_mul_cancel₀ _ ha.ne']
  refine le_trans ?_ hl
  calc
    _ ≤ (1-η)^2 * (t:ℝ)^((J.card:ℝ)/S) * (n:ℝ)^((v:ℝ)-(J.card:ℝ)/S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he' (by positivity)) (by positivity)
    _ = ((1-η)*(n:ℝ)^v) * ((1-η)*((t:ℝ)/n)^((J.card:ℝ)/S)) := by
      rw [div_rpow (by positivity) (by positivity),rpow_sub (by positivity : (0:ℝ) < n),
        rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

end Thresholds.App

