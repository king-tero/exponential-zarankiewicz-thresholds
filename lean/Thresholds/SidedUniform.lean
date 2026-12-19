import Thresholds.PrimeNear
import Thresholds.SidedArray
import Thresholds.SidedScale
import Mathlib.FieldTheory.Finite.Basic

/-! Uniform lower bound in the sided problem. The cutoff depends on the error alone. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds
open Real Filter

theorem prime_above {δ : ℝ} (hd : 0 < δ) (Q : ℕ) (c : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∃ q : ℕ, q.Prime ∧ Q ≤ q ∧ x ≤ q ∧
      (q : ℝ) ≤ (1+δ)*x ∧ c / √(q:ℝ) ≤ δ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Clean.clean_decay c).eventually (ge_mem_nhds hd))
  filter_upwards [prime_near hd, eventually_ge_atTop ((max Q N : ℕ) : ℝ)] with x hx h
  obtain ⟨q,hp,hxq,hq⟩ := hx
  have hq' : max Q N ≤ q := by exact_mod_cast (h.trans hxq)
  exact ⟨q,hp,le_of_max_le_left hq',hxq,hq,hN q (le_of_max_le_right hq')⟩

namespace Sided

theorem target_large {s : ℕ} {a : ℝ} (ha : 1 ≤ a) : 2*s^2 ≤ targetT s a := by
  have h : 2*(s : ℝ)^2 ≤ (targetT s a : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil (2*a*(s:ℝ)^2))
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  exact_mod_cast h


/-- Theorem 1 with the exact product as the sufficient threshold. -/
theorem sided_product {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ {m n s t : ℕ} {a : ℝ}, 1 ≤ n → 2 ≤ s → 1 ≤ a →
      (m : ℝ) ≤ (n : ℝ)^a → X ≤ (n : ℝ)^(1/(s:ℝ)) → sidedWidth a s < t →
      ∃ A : Fin m → Fin n → Prop, avoids A s t ∧
        (1-ε) * (m : ℝ) * (n : ℝ)^(1-1/(s:ℝ)) ≤ (ones A : ℝ) := by
  have hd : 0 < ε/2 := by positivity
  obtain ⟨X, hX⟩ := eventually_atTop.1 (prime_above hd (2^40) 1)
  refine ⟨X, ?_⟩
  intro m n s t a hn hs ha hm hx ht
  obtain ⟨q,hp,hq,hxq,hq',hv⟩ := hX _ hx
  have : Fact q.Prime := ⟨hp⟩
  have hcard := ZMod.card q
  obtain ⟨A,hA,hE⟩ := sided_finite (m := m) (n := n) (s := s) (t := t)
    (ZMod q) (by rwa [hcard]) hs (target_large ha) rfl
    (by rw [hcard]; exact arity_bound hn hs ha hm hxq)
    (by rw [hcard]; exact (root_le_iff (by omega)).mp hxq) ht
  rw [hcard] at hE
  refine ⟨A,hA,?_⟩
  simpa only [show 2 * (ε / 2) = ε by ring] using transfer_density hn hs hd hxq hq' hv hE


/-- Theorem 1, uniform in both sides, the real exponent and the forbidden sizes. -/
theorem sided_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ {m n s t : ℕ} {a : ℝ}, 1 ≤ n → 2 ≤ s → 1 ≤ a →
      (m : ℝ) ≤ (n : ℝ)^a → X ≤ (n : ℝ)^(1/(s:ℝ)) →
      (2 : ℝ)^((s:ℝ) + 40 * √(a*s)) < t →
      ∃ A : Fin m → Fin n → Prop, avoids A s t ∧
        (1-ε) * (m : ℝ) * (n : ℝ)^(1-1/(s:ℝ)) ≤ (ones A : ℝ) := by
  obtain ⟨X,hX⟩ := sided_product he
  refine ⟨X, ?_⟩
  intro m n s t a hn hs ha hm hx ht
  exact hX hn hs ha hm hx (Nat.cast_lt.mp ((sided_width_bound hs ha).trans_lt ht))

end Sided
end Thresholds

