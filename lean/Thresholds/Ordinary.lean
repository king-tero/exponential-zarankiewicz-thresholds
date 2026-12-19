import Thresholds.ColourTheorem
import Thresholds.ColourDensity
import Thresholds.ColourGraph
import Thresholds.Exponential
import Thresholds.KST

/-! Uniform ordinary lower bound, with the forbidden graph in Mathlib. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Colour

open Filter Real

variable {d s t n : ℕ}

/-- Use a small multiplicative margin when choosing the field. The number of
available vertices then exceeds n, uniformly in the list size. -/
theorem exact_colouring (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (Q : ℕ) :
    ∃ X : ℝ, ∀ {n s : ℕ}, 1 ≤ n → 2 ≤ s → X ≤ (n:ℝ)^(1/(s:ℝ)) →
      ∃ q : ℕ, q.Prime ∧ Q ≤ q ∧ (q:ℝ) ≤ (1+δ)^2*(n:ℝ)^(1/(s:ℝ)) ∧
        possible (Fin q) d s (level d s) n := by
  obtain ⟨q₀,hq₀⟩ := eventually_atTop.1 (colouring_uniform hd)
  obtain ⟨X,hX⟩ := eventually_atTop.1 (prime_above hδ (max q₀ Q) 2)
  refine ⟨X,?_⟩
  intro n s hn hs hx
  let x := (n:ℝ)^(1/(s:ℝ))
  have hx' : X ≤ (1+δ)*x :=
    hx.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  obtain ⟨q,hp,hq,hlo,hhi,hv⟩ := hX _ hx'
  obtain ⟨N,hN,h⟩ := hq₀ q (le_of_max_le_left hq) hp.isPrimePow s hs
  refine ⟨q,hp,le_of_max_le_right hq,?_,possible_mono h (large_enough hn hs hδ hδ' hlo hv hN) le_rfl⟩
  rwa [pow_two, mul_assoc]

theorem ordinary_product {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ {n s t : ℕ}, 1 ≤ n → 2 ≤ s → X ≤ (n:ℝ)^(1/(s:ℝ)) →
      ordinaryWidth s < t → (1/2-ε)*(n:ℝ)^(2-1/(s:ℝ)) ≤
        (SimpleGraph.extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := by
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1/2 := min_le_right _ _
  obtain ⟨X,hX⟩ := exact_colouring (by decide : 2 ≤ 2) hd hd' 0
  refine ⟨max X (1/δ),?_⟩
  intro n s t hn hs hx ht
  obtain ⟨q,hp,_,hh,hc⟩ := hX hn hs (le_of_max_le_left hx)
  rw [level_two hs] at hc
  have h := possible_extremalNumber hc hp.pos ht
  refine le_trans ?_ (graph_density hn hs hd hd' (le_of_max_le_right hx) hh h)
  exact mul_le_mul_of_nonneg_right (by linarith [show δ ≤ ε/2 from min_le_left _ _])
    (by positivity)


/-- Theorem 2 in terms of the ordinary extremal number. -/
theorem ordinary_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ {n s t : ℕ}, 1 ≤ n → 2 ≤ s → X ≤ (n:ℝ)^(1/(s:ℝ)) →
      graphScaleBase^s * 2^(84 * √(s:ℝ)) < t →
        (1/2-ε)*(n:ℝ)^(2-1/(s:ℝ)) ≤
          (SimpleGraph.extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := by
  obtain ⟨X,hX⟩ := ordinary_product he
  refine ⟨X,?_⟩
  intro n s t hn hs hx ht
  exact hX hn hs hx (Nat.cast_lt.mp ((ordinary_width_bound hs).trans_lt ht))

theorem ordinary_4571 {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ᶠ s : ℕ in atTop, ∀ {n t : ℕ}, 1 ≤ n → X ≤ (n:ℝ)^(1/(s:ℝ)) →
      (4571/1000:ℝ)^s < t → (1/2-ε)*(n:ℝ)^(2-1/(s:ℝ)) ≤
        (SimpleGraph.extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := by
  obtain ⟨X,hX⟩ := ordinary_uniform he
  refine ⟨X,?_⟩
  filter_upwards [eventual_4571, eventually_ge_atTop 2] with s h hs
  exact fun hn hx ht => hX hn hs hx (h.trans ht)

/-- At every fixed pair above the exact sufficient threshold, the exponent is sharp. -/
theorem ordinary_sharp (hs : 2 ≤ s) (ht : ordinaryWidth s < t) :
    ∀ᶠ n : ℕ in atTop,
      (1/4:ℝ)*(n:ℝ)^(2-1/(s:ℝ)) ≤
        (SimpleGraph.extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) ∧
      (SimpleGraph.extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) ≤
        ((((t-1:ℕ):ℝ)^(1/(s:ℝ)) + ((s-1:ℕ):ℝ))/2)*(n:ℝ)^(2-1/(s:ℝ)) := by
  obtain ⟨X,hX⟩ := ordinary_product (by norm_num : (0:ℝ) < 1/4)
  have hx : Tendsto (fun n : ℕ => (n:ℝ)^(1/(s:ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1/(s:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,hx.eventually (eventually_ge_atTop X)] with n hn hn'
  exact ⟨by simpa only [show (1:ℝ)/2-1/4 = 1/4 by norm_num] using hX hn hs hn' ht,
    kst_upper n t hs⟩

end Thresholds.Colour

