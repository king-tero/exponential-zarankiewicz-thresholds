import Thresholds.PartPattern
import Thresholds.AppExtremal

/-! From occurrence bounds over prime fields to prescribed part sizes. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Partite

open Filter Real

theorem occurrences_limit {X : Type*} [Finite X] {d S J t : ℕ} {F : Finset (Finset X)}
    (w : F → Fin d → X) (hS : 2 ≤ S) (he : F.card ≤ S^2)
    {h : ℕ} (hh : 0 < h)
    (hparts : ∀ᶠ q : ℕ in atTop, q.Prime → h^F.card ≤ q → h ≤ q → ∀ k : ℕ,
      (∀ N, Colour.sizeOK q S N → k ≤ N) →
      ∃ R : (Fin d → Fin k) → Prop, avoids R S J t ∧
        (k.descFactorial (Nat.card X) : ℝ) *
          ((h : ℝ)^F.card * (q : ℝ)^(-(F.card : ℝ)) - 2 * (q : ℝ)^(-((S : ℝ)^2)-2)) ≤
          (occurrences w R : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ R : (Fin d → Fin k) → Prop, avoids R S J t ∧
      ((h : ℝ)^F.card - ε) * (k : ℝ)^((Nat.card X : ℝ) - (F.card : ℝ)/S) ≤
        (occurrences w R : ℝ) := by
  obtain ⟨δ, hδ, hδ', Q, hN⟩ := App.copy_estimate (Nat.card X) hS he
    (by positivity : 0 < ε / (h : ℝ)^F.card)
  obtain ⟨P, hP⟩ := eventually_atTop.mp hparts
  have lim := (App.root_growth hS).const_mul_atTop (show 0 < 1 + δ by positivity)
  filter_upwards [hN, eventually_ge_atTop 1,
    lim.eventually (prime_above hδ (max Q (max P (max (h^F.card) h))) 2)]
    with k hest hk hpr
  obtain ⟨q, hp, hq, hlo, hhi, hv⟩ := hpr
  have hqP := le_of_max_le_right hq
  have hqh := le_of_max_le_right hqP
  obtain ⟨R, hR, hr⟩ := hP q (le_of_max_le_left hqP) hp
    (le_of_max_le_left hqh) (le_of_max_le_right hqh) k
    (fun _ hsize => Colour.large_enough hk hS hδ hδ' hlo hv hsize)
  have hl := hest q (le_of_max_le_left hq) (by rwa [pow_two, mul_assoc])
  rw [Nat.cast_pow] at hl
  have hA : 1 ≤ (h : ℝ)^F.card := one_le_pow₀ (Nat.one_le_cast.mpr hh)
  have hm := mul_le_mul_of_nonneg_left hl (zero_le_one.trans hA)
  rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)] at hm
  refine ⟨R, hR, hm.trans (le_trans ?_ hr)⟩
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sub]
  exact sub_le_sub_left (le_mul_of_one_le_left (by positivity) hA) _

end Thresholds.Partite
