import Thresholds.AppPruneEstimate
import Thresholds.PartBounds

/-! Palette sizes over a fixed pattern, uniformly in the number of colours retained. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App

open Filter Real Thresholds.Colour

variable {d S J : ℕ}

def available (S : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ᶠ q : ℕ in atTop, q.Prime → ∀ k : ℕ, (∀ N, sizeOK q S N → k ≤ N) → P q k

theorem ordinary_available (hd : 2 ≤ d) (hs : 2 ≤ S) :
    available S (fun q k => possible (Fin q) d S (level d S) k) := by
  filter_upwards [colouring_uniform hd] with q h
  intro hp k hk
  obtain ⟨N,hN,hf⟩ := h hp.isPrimePow S hs
  exact possible_mono hf (hk _ hN) le_rfl

theorem parts_available (hd : 2 ≤ d) (hS : 32 ≤ S) (hj : 1 ≤ J)
    (hJ : J ≤ S) (hw : extensionRows d S ≤ 2*S) :
    available S (fun q k => Partite.possible (Fin q) d S J (Partite.level d S J) k) := by
  rw [Partite.level,ite_eq_left (And.intro hS hw)]
  exact Partite.part_possible hd hS hj hJ hw

theorem palette_sizes {P : ℕ → ℕ → Prop} (v e : ℕ) (hS : 2 ≤ S)
    (hP : available S P) {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℕ, e ≤ H ∧ ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, H ≤ h → h^S ≤ k →
      ∃ q : ℕ, h ≤ q ∧ P q k ∧ ∀ m : ℕ,
        k.descFactorial v * h.descFactorial e ≤ m * q.descFactorial e →
        (1-ε) * (h:ℝ)^e * (k:ℝ)^((v:ℝ)-(e:ℝ)/S) ≤ (m:ℝ) := by
  obtain ⟨δ,hδ,_,H,hH,hN⟩ := prune_estimate v e hS he
  let η := min δ (1/2)
  have hη : 0 < η := lt_min hδ (by norm_num)
  have hη' : η ≤ 1/2 := min_le_right _ _
  have hl : 1+η ≤ 1+δ := by linarith only [show η ≤ δ from min_le_left _ _]
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp hP
  have lim := (root_growth hS).const_mul_atTop (show 0 < 1+η by positivity)
  refine ⟨H,hH,?_⟩
  filter_upwards [hN, eventually_ge_atTop 1, lim.eventually (prime_above hη Q 2)]
    with k hk hk' hpr
  intro h hh hs
  obtain ⟨q,hp,hq,hlo,hhi,hv⟩ := hpr
  have hx : (k:ℝ)^(1/(S:ℝ)) ≤ q :=
    (le_mul_of_one_le_left (by positivity) (by linarith : (1:ℝ) ≤ 1+η)).trans hlo
  have hhq : h ≤ q := by
    have ha := pow_le_pow_left₀ (by positivity) hx S
    rw [← rpow_mul_natCast (by positivity),one_div_mul_cancel (by positivity : (S:ℝ) ≠ 0),
      rpow_one] at ha
    apply (Nat.pow_le_pow_iff_left (show S ≠ 0 by omega)).mp
    exact hs.trans (by exact_mod_cast ha)
  refine ⟨q,hhq,hQ q hq hp k (fun _ h => large_enough hk' hS hη hη' hlo hv h),
    hk q h hh hhq (hhi.trans ?_)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hl) (by positivity)

end Thresholds.App

