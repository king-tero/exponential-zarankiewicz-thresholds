import Thresholds.PartMain
import Thresholds.PartFloor
import Thresholds.PartGrouping
import Thresholds.PartExclude
import Thresholds.PartComplete
import Thresholds.FlexScale

/-! A smaller sufficient threshold as a function of the largest colour class. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Partite

open Real Filter

variable {S J h t d n : ℕ}

def level (d S J : ℕ) : ℕ :=
  if 32 ≤ S ∧ extensionRows d S ≤ 2*S then App.flexLevel S J (mainTarget d S)
  else Colour.level d S

def free (H : App.Host n) (d S J t : ℕ) : Prop :=
  ∀ {X : Type} (F : Finset (Finset X)), F.card = S → (∀ f ∈ F, f.card = d-1) →
    bounded F d J → ¬ App.containsCone H F t

private theorem bernoulli (d k : ℕ) : (d+k)*d^k ≤ d*(d+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_right (d+1) ih, Nat.zero_le (k*d^k)]

private theorem factorial (d : ℕ) (hd : 0 < d) : d * d.factorial ≤ d^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [Nat.factorial_succ, pow_succ', Nat.mul_le_mul_left_iff (by omega)]
    calc
      (d+1)*d.factorial = d*d.factorial + d.factorial := by ring
      _ ≤ d^d + d^d := Nat.add_le_add ih (Nat.factorial_le_pow _)
      _ ≤ (d+1)^d := by
        apply le_of_mul_le_mul_left _ (show 0 < d by omega)
        simpa only [add_mul,mul_add] using bernoulli d d

private theorem coefficient (hd : 2 ≤ d) (hs : 2 ≤ S) (h : ℕ) :
    (h:ℝ)*(d:ℝ)^(1/(S:ℝ)-d) ≤ (h:ℝ)/d.factorial := by
  have hf : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos _
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hr : (d:ℝ)^(1/(S:ℝ)) ≤ d :=
    rpow_le_self_of_one_le h1 (one_div_le_one_div_of_le (by norm_num)
      (show (1:ℝ) ≤ S by exact_mod_cast (show 1 ≤ S by omega)) |>.trans (by norm_num))
  have hl : (d:ℝ) * d.factorial ≤ (d:ℝ)^d := by exact_mod_cast factorial d (by omega)
  rw [rpow_sub (by positivity), rpow_natCast, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hf,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hr hf.le).trans hl) (by positivity)


/-- A single simple d-graph excludes all such bases, with no part restrictions
on the embeddings. The density multiplier h may be chosen before taking n large. -/
theorem smaller (hd : 2 ≤ d) (hS : 2 ≤ S) (hj : 1 ≤ J) (hJ : J ≤ S)
    (hh : 0 < h) (ht : h^S * level d S J < t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ H : App.Host n, (∀ f, H f → f.card = d) ∧ free H d S J t ∧
      ((h:ℝ)*(d:ℝ)^(1/(S:ℝ)-d)-ε)*(n:ℝ)^((d:ℝ)-1/(S:ℝ)) ≤ (App.edges H d:ℝ) := by
  by_cases hb : 32 ≤ S ∧ extensionRows d S ≤ 2*S
  · rw [level,ite_eq_left hb] at ht
    obtain ⟨η,hη,hN⟩ := floor_transfer hd hS hh he
    have hlim := floor_growth d hd
    have hP := sample_parts hS hh (part_possible hd hb.1 hj hJ hb.2) hη
    filter_upwards [hN, hlim.eventually hP,hlim.eventually (eventually_gt_atTop 0)]
      with n hn hp hk
    obtain ⟨q,hq,hq',hc,hl⟩ := hp
    obtain ⟨R,hR,ha⟩ := large_group hc hq hq' ht
    obtain ⟨e⟩ : Nonempty (Fin d × Fin (n/d) ↪ Fin n) :=
      Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,mul_comm]
        exact Nat.div_mul_le_self _ _)
    refine ⟨imageHost e R,uniform e R,fun F hF hu hB =>
      excludes e hR hd hk (by omega) hS F hF hu hB, hn.trans (hl.trans ?_)⟩
    rw [div_le_iff₀' (by positivity)]
    exact_mod_cast ha.trans (Nat.mul_le_mul_left q (image_edges e R))
  rw [level,ite_eq_right hb] at ht
  filter_upwards [App.extremal_lower hd hS hh ht he] with n hn
  obtain ⟨H,hH,hc⟩ := hn
  let G : App.Host n := fun f => f.card = d ∧ H f
  have hg : App.avoids G d S t := by
    intro E hi hs
    refine (Set.ncard_le_ncard ?_).trans_lt (hH E hi hs)
    exact fun _ hx => ⟨hx.1,fun i => (hx.2 i).2⟩
  have hge : App.edges G d = App.edges H d := by
    simp [G,App.edges]
  refine ⟨G,fun _ h => h.1,fun F hF hu _ => App.excludes_cone hg F hF hu,?_⟩
  rw [hge]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub (coefficient hd hS h) (le_refl ε))
    (by positivity)).trans hc


private theorem comparison (hJ : J ≤ S) :
    graphScaleBase^S ≤ 4^(S-J)*graphScaleBase^J * (2:ℝ)^(S:ℝ) := by
  have hp : 0 < graphScaleBase := by linarith [graphScaleBase_ge_four]
  calc
    _ = graphScaleBase^(S-J) * graphScaleBase^J := by rw [← pow_add,Nat.sub_add_cancel hJ]
    _ ≤ (4*2:ℝ)^(S-J) * graphScaleBase^J := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ hp.le (by linarith [graphScaleBase_bounds.2]) _
    _ = 4^(S-J)*graphScaleBase^J * (2:ℝ)^(S-J) := by rw [mul_pow,mul_right_comm]
    _ ≤ _ := by
      rw [rpow_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
        (by positivity)

theorem level_upper (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ S J : ℕ, 2 ≤ S → J ≤ S →
      (level d S J:ℝ) ≤ 4^(S-J) * graphScaleBase^J * 2^(C * √S) := by
  obtain ⟨C,hC,_,h⟩ := Colour.level_upper hd
  let a := 4*d-2
  have ha : 1 ≤ a := by unfold a; omega
  have hbase : 0 < graphScaleBase := by linarith [graphScaleBase_ge_four]
  refine ⟨C + 80*√a,by positivity,?_⟩
  intro S J hS hJ
  have hT := target_lower (S := S) hd
  have he : √((mainTarget d S:ℝ)/(2*S)) = √a * √S := by
    rw [mainTarget, show 8*d-4 = 2*a by unfold a; omega]
    push_cast
    rw [show (2 * (a:ℝ)) * (S:ℝ)^2 / (2*S) = a*S by field_simp, sqrt_mul (by positivity)]
  rw [level]
  split
  · refine (App.flex_bound hS hJ hT).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity))
    rw [he]
    linarith [mul_nonneg hC.le (sqrt_nonneg (S:ℝ))]
  rename_i hs
  have hs' : (S:ℝ) ≤ 80 * √a * √S := by
    by_cases hj : 32 ≤ S
    · have hw : 2*S < extensionRows d S := lt_of_not_ge (fun hx => hs ⟨hj,hx⟩)
      have hw' : 2*(S:ℝ) < App.flexRows S (mainTarget d S) := by
        exact_mod_cast (show 2*S < App.flexRows S (mainTarget d S) from hw)
      have hu := (App.flex_parameters hS hT).1
      rw [he] at hu
      linarith [Nat.cast_nonneg (α := ℝ) S]
    have hu : (S:ℝ) ≤ 32 := by exact_mod_cast (show S ≤ 32 by omega)
    have hv : 1 ≤ √a := one_le_sqrt.mpr (by exact_mod_cast ha)
    have hw : 1 ≤ √S := one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ S by omega))
    linarith [one_le_mul_of_one_le_of_one_le hv hw]
  refine (h S hS).trans ((mul_le_mul_of_nonneg_right (comparison hJ) (by positivity)).trans ?_)
  rw [mul_assoc (_ * graphScaleBase^J), ← rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith)) (by positivity)

theorem complete_lower {I : Type} [Fintype I] [Nonempty I] {u : I → ℕ}
    (hu : ∀ i, 0 < u i) (hle : ∀ i, u i ≤ J) (hJ : J ≤ S) (hS : 2 ≤ S)
    (hc : ∏ i, u i = S) (hd : Fintype.card I + 1 = d)
    (hh : 0 < h) (ht : h^S * level d S J < t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ H : App.Host n, (∀ f, H f → f.card = d) ∧
      ¬ App.containsCone H (complete u) t ∧
      ((h:ℝ)*(d:ℝ)^(1/(S:ℝ)-d)-ε)*(n:ℝ)^((d:ℝ)-1/(S:ℝ)) ≤ (App.edges H d:ℝ) := by
  subst d
  obtain ⟨i⟩ := ‹Nonempty I›
  have hI : 2 ≤ Fintype.card I + 1 := Nat.succ_le_succ (Fintype.card_pos_iff.mpr ⟨i⟩)
  filter_upwards [smaller hI hS ((hu i).trans_le (hle i)) hJ hh ht he] with n hn
  obtain ⟨H,hH,hF,hc'⟩ := hn
  exact ⟨H,hH,hF _ ((complete_card u).trans hc) (complete_uniform u) (complete_bounded hu hle),hc'⟩

end Thresholds.Partite

