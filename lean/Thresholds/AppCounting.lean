import Thresholds.AppSampling
import Thresholds.AppBudget
import Thresholds.AppFixed
import Thresholds.AppFull
import Thresholds.AppExtremal
import Thresholds.AppCopies

/-! Pattern counts, keeping the exponent saved in the ambient union bound. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Thresholds.Colour Thresholds.Clean Filter Real

variable {d v S n t : ℕ}

def supports (d S t E : ℕ) (J : Finset (Finset (Fin v))) : Prop :=
    ∀ᶠ q : ℕ in atTop, q.Prime → ∀ n : ℕ, (∀ N, sizeOK q S N → n ≤ N) →
      ∃ F : Host n, avoids F d S t ∧
        (n.descFactorial v:ℝ)*((q:ℝ)^(-(J.card:ℝ)) - 2*(q:ℝ)^(-(E:ℝ)-2)) ≤
          (injections J F:ℝ)

private theorem error_lt_one (E q : ℕ) (hp : q.Prime) : 2*(q:ℝ)^(-(E:ℝ)-2) < 1 := by
  apply lt_of_le_of_lt _ (twice_small (S := 0) hp.two_le)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by norm_num)

theorem supports_main {E T : ℕ} (hd : 2 ≤ d) (hS : 32 ≤ S) (hT : mainTarget d S ≤ T)
    (hE : E + Colour.budget d S (2*S + lowerCuts S + flexRows S T) + 3 ≤ T)
    (ht : flexLevel S S T < t) (J : Finset (Finset (Fin v))) :
    supports d S t E J := by
  filter_upwards [fixed_main_at hd hS hT hE] with q h
  intro hp n hn
  have : Fact q.Prime := ⟨hp⟩
  obtain ⟨U,hU,hG⟩ := h (ZMod q) (ZMod.card q)
  have h' := sample_zero _ (hn _ hU) J ht (error_lt_one E q hp) hG
  rwa [ZMod.card] at h'

/-- The number of vertices required is chosen before drawing the functional. -/
theorem fixed_host (hd : 2 ≤ d) (hS : 2 ≤ S) (ht : level d S < t)
    (J : Finset (Finset (Fin v))) :
    supports d S t (edgeBudget d S) J := by
  let E := edgeBudget d S
  have he : 0 < E := lt_of_lt_of_le (by positivity) (budget_lower hd hS)
  by_cases hmain : 32 ≤ S ∧ extensionRows d S ≤ 4*S
  · have hE : E + Colour.budget d S (2*S + lowerCuts S + extensionRows d S) + 3 ≤ mainTarget d S := by
      unfold E edgeBudget at he ⊢
      rw [ite_eq_left hmain] at he ⊢
      omega
    rw [level, ite_eq_left hmain] at ht
    exact supports_main hd hmain.1 le_rfl hE ht J
  · have hE : E + Colour.budget d S S + 2 ≤ 4*d*S^2 := by
      unfold E edgeBudget at he ⊢
      rw [ite_eq_right hmain] at he ⊢
      omega
    filter_upwards [fixed_fallback hd hS hE] with q h
    intro hp n hn
    have : Fact q.Prime := ⟨hp⟩
    have hU : n ≤ (Set.univ : Set (Point (ZMod q) S 0)).ncard := by
      simpa [Point, Nat.card_eq_fintype_card, ZMod.card] using hn _ (exact_size q S)
    have hG := h (ZMod q) (ZMod.card q)
    rw [level, ite_eq_right hmain] at ht
    have h' := sample_zero _ hU J ht (error_lt_one E q hp) (hG.trans (le_mul_of_one_le_left
      (by positivity) (by norm_num : (1:ℝ) ≤ 2)))
    rwa [ZMod.card] at h'


theorem labelled_of_support {E : ℕ} (hS : 2 ≤ S)
    {J : Finset (Finset (Fin v))} (h : supports d S t E J) (he : J.card ≤ E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ F : Host n, avoids F d S t ∧
      (1-ε)*(n:ℝ)^((v:ℝ) - (J.card:ℝ)/S) ≤ (injections J F:ℝ) := by
  obtain ⟨δ,hδ,hδ',Q,hN⟩ := copy_estimate v hS he hε
  obtain ⟨P,hP⟩ := eventually_atTop.1 h
  have lim := (root_growth hS).const_mul_atTop (show 0 < 1+δ by positivity)
  filter_upwards [hN, eventually_ge_atTop 1, lim.eventually (prime_above hδ (max Q P) 2)]
    with n hne hn hpr
  obtain ⟨q,hp,hq,hlo,hhi,hv⟩ := hpr
  obtain ⟨F,hF,hi⟩ := hP q (le_of_max_le_right hq) hp n
    (fun _ h => large_enough hn hS hδ hδ' hlo hv h)
  refine ⟨F,hF,(hne q (le_of_max_le_left hq) ?_).trans hi⟩
  rwa [pow_two, mul_assoc]

theorem labelled_lower (hd : 2 ≤ d) (hS : 2 ≤ S) (ht : level d S < t)
    (J : Finset (Finset (Fin v))) (he : J.card ≤ edgeBudget d S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ F : Host n, avoids F d S t ∧
      (1-ε)*(n:ℝ)^((v:ℝ) - (J.card:ℝ)/S) ≤ (injections J F:ℝ) :=
  labelled_of_support hS (fixed_host hd hS ht J) he hε

theorem restrict_copies (J : Finset (Finset (Fin v))) (hJ : ∀ e ∈ J, e.card = d)
    (F : Host n) : copies J (fun e => e.card = d ∧ F e) = copies J F := by
  unfold copies injections
  congr 2
  ext f
  exact ⟨fun h e he => (h e he).2, fun h e he => ⟨(Finset.card_map f).trans (hJ e he),h e he⟩⟩

/-- Unlabelled copies, with isolated vertices included in the image. -/
theorem counting_of_support {E : ℕ} (hS : 2 ≤ S)
    {J : Finset (Finset (Fin v))} (h : supports d S t E J) (hJ : ∀ e ∈ J, e.card = d)
    (he : J.card ≤ E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ F : Host n, (∀ e, F e → e.card = d) ∧ avoids F d S t ∧
      (1/(automorphisms J:ℝ)-ε)*(n:ℝ)^((v:ℝ) - (J.card:ℝ)/S) ≤ (copies J F:ℝ) := by
  have ha : 0 < (automorphisms J:ℝ) := by exact_mod_cast automorphisms_pos J
  filter_upwards [labelled_of_support hS h he (mul_pos hε ha)] with n hn
  obtain ⟨F,hF,hc⟩ := hn
  refine ⟨fun e => e.card = d ∧ F e,fun _ h => h.1,?_,?_⟩
  · intro E hi hs
    refine (Set.ncard_le_ncard ?_).trans_lt (hF E hi hs)
    exact fun _ h => ⟨h.1,fun i => (h.2 i).2⟩
  rw [restrict_copies J hJ, ← mul_le_mul_iff_left₀ ha, ← Nat.cast_mul, copies_mul]
  refine le_trans (le_of_eq ?_) hc
  field_simp

/-- Unlabelled copies, with isolated vertices included in the image. -/
theorem counting_lower (hd : 2 ≤ d) (hS : 2 ≤ S) (ht : level d S < t)
    (J : Finset (Finset (Fin v))) (hJ : ∀ e ∈ J, e.card = d)
    (he : J.card ≤ edgeBudget d S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ F : Host n, (∀ e, F e → e.card = d) ∧ avoids F d S t ∧
      (1/(automorphisms J:ℝ)-ε)*(n:ℝ)^((v:ℝ) - (J.card:ℝ)/S) ≤ (copies J F:ℝ) :=
  counting_of_support hS (fixed_host hd hS ht J) hJ he hε

end Thresholds.App
