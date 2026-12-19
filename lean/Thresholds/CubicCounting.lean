import Thresholds.FlexCounting
import Thresholds.CubicRows
import Thresholds.CubicWidth
import Thresholds.CubicCost

/-! Tradeoff between an edge budget on the cubic scale and the exponential base. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.App
open Filter Real Topology

def cubicBase (c : ℝ) : ℝ := graphScaleBase * 2^(6 * √(6*c))

private theorem cubic_base_gap {c b : ℝ} (hb : cubicBase c < b) :
    ∃ r : ℝ, c < r ∧ cubicBase r < b := by
  have h : Continuous cubicBase := by
    unfold cubicBase
    simp_rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    fun_prop
  have ht : Tendsto cubicBase (𝓝[>] c) (𝓝 (cubicBase c)) :=
    h.continuousAt.mono_left nhdsWithin_le_nhds
  exact ((show ∀ᶠ r in 𝓝[>] c, c < r from self_mem_nhdsWithin).and
    (ht.eventually_lt_const hb)).exists

private def loss (S T : ℕ) : ℝ :=
  3*(flexRows S T:ℝ) + 3*scaleV T + 2 + 2*logb 2 T

theorem cubic_width {T : ℕ → ℕ} {r b : ℝ}
    (ht : Tendsto (fun S => (T S:ℝ)/(S:ℝ)^3) atTop (𝓝 r))
    (hr : 0 < r) (hb : cubicBase r < b) :
    ∀ᶠ S : ℕ in atTop, 4 ≤ T S → (flexLevel S S (T S):ℝ) < b^S := by
  have h2 := tendsto_natCast_atTop_atTop.const_div_atTop (2:ℝ)
  have h := ((((flex_rows_limit ht).const_mul 3).add ((v_limit ht).const_mul 3)).add h2).add
    ((cubic_log ht hr).const_mul 2)
  have h' : Tendsto (fun S : ℕ => loss S (T S)/S) atTop (𝓝 (6*√(6*r))) := by
    rw [show (3:ℝ)*(2*√(6*r)) + 3*0 + 0 + 2*0 = 6*√(6*r) by ring] at h
    simpa only [loss,add_div,mul_div_assoc] using h
  have hb' : Tendsto (fun S : ℕ => graphScaleBase * (2:ℝ)^(loss S (T S)/S))
      atTop (𝓝 (cubicBase r)) := by
    simpa only [cubicBase,rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] using
      (h'.const_mul (log 2)).rexp.const_mul graphScaleBase
  filter_upwards [hb'.eventually_lt_const hb, eventually_gt_atTop 0] with S hs hS
  intro hT
  have hbase : 0 < graphScaleBase := by linarith [graphScaleBase_ge_four]
  have hp := pow_lt_pow_left₀ hs (by positivity) hS.ne'
  rw [mul_pow, ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    div_mul_cancel₀ _ (by positivity : (S:ℝ) ≠ 0)] at hp
  exact (fine_width hT).trans_lt hp


/-- For each large S the pattern and t are fixed before n tends to infinity. -/
theorem cubic_counting {d : ℕ} (hd : 2 ≤ d) {E : ℕ → ℕ} {c b : ℝ} (hc : 0 ≤ c)
    (he : Tendsto (fun S => (E S:ℝ)/(S:ℝ)^3) atTop (𝓝 c))
    (hb : cubicBase c < b) :
    ∀ᶠ S : ℕ in atTop, ∀ {t v : ℕ}, b^S ≤ (t:ℝ) →
      ∀ J : Finset (Finset (Fin v)), (∀ e ∈ J, e.card = d) → J.card ≤ E S →
      ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∃ F : Host n, (∀ e, F e → e.card = d) ∧ avoids F d S t ∧
        (1/(automorphisms J:ℝ)-ε)*(n:ℝ)^((v:ℝ) - (J.card:ℝ)/S) ≤ (copies J F:ℝ) := by
  obtain ⟨r,hr,hb'⟩ := cubic_base_gap hb
  have hr' := hc.trans_lt hr
  have ht := cubic_target hr'
  filter_upwards [cubic_room d hr' hr ht he (flex_rows_limit ht),
    cubic_width ht hr' hb',eventually_ge_atTop 32] with S hT hl hS
  intro t v ht' J hJ hE ε hε
  have h4 : 4 ≤ mainTarget d S := (show 4 ≤ 12*S^2 by nlinarith).trans (target_lower hd)
  exact counting_at hd hS hT.1 hT.2 (Nat.cast_lt.mp ((hl (h4.trans hT.1)).trans_le ht'))
    J hJ hE hε

theorem cubic_eight : cubicBase (1/384) < 8 := by
  have hw : √(6*(1/384:ℝ)) = 1/8 := by
    rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  apply lt_of_pow_lt_pow_left₀ 16 (by norm_num)
  rw [cubicBase, hw, mul_pow, graphScaleBase_pow, ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (6:ℝ)*(1/8)*(↑(16:ℕ)) = ↑(12:ℕ) by norm_num, rpow_natCast]
  norm_num

/-- Explicit constants with integral edge and threshold comparisons. -/
theorem base_eight_counting {d : ℕ} (hd : 2 ≤ d) :
    ∀ᶠ S : ℕ in atTop, ∀ {t v : ℕ}, 8^S ≤ t →
      ∀ J : Finset (Finset (Fin v)), (∀ e ∈ J, e.card = d) → 384 * J.card ≤ S^3 →
      ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∃ F : Host n, (∀ e, F e → e.card = d) ∧ avoids F d S t ∧
        (1/(automorphisms J:ℝ)-ε)*(n:ℝ)^((v:ℝ) - (J.card:ℝ)/S) ≤ (copies J F:ℝ) := by
  have h := cubic_target (show (0:ℝ) < 1/384 by norm_num)
  filter_upwards [cubic_counting hd (by norm_num) h cubic_eight] with S hS
  intro t v ht J hJ he ε hε
  have he' : 384 * (J.card:ℝ) ≤ (S:ℝ)^3 := by exact_mod_cast he
  exact hS (by exact_mod_cast ht) J hJ
    (Nat.cast_le.mp ((show (J.card:ℝ) ≤ 1/384 * (S:ℝ)^3 by linarith).trans (Nat.le_ceil _))) hε

end Thresholds.App

