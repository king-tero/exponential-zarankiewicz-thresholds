/-
Short multiplicative intervals, derived from the adapted proof of the
prime number theorem in PNT.Consequences. See PNT/LICENSE and PNT/CITATION.cff.
-/
import PNT.Consequences

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds

open Filter Asymptotics
open scoped Chebyshev Topology

/-- For every fixed positive relative width, all sufficiently large real
intervals of that relative width contain a natural prime. -/
theorem prime_near {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p : ℝ) ≤ (1 + ε) * x := by
  let c := 1 + ε
  have hc : 1 < c := lt_add_of_pos_right 1 h
  have hc₀ : 0 < c := zero_lt_one.trans hc
  have hθ : Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (eventually_ne_atTop (0 : ℝ))).mp PNT.chebyshev_asymptotic
  have hθc : Tendsto (fun x : ℝ => θ (c * x) / (c * x) * c) atTop (𝓝 c) := by
    simpa only [one_mul, Function.comp_def, id] using
      (hθ.comp (tendsto_id.const_mul_atTop hc₀)).mul_const c
  filter_upwards [eventually_gt_atTop (0 : ℝ), hθ.eventually_lt hθc hc] with x hx hlt
  have hinc : θ x < θ (c * x) := by
    field_simp at hlt
    simpa only [mul_comm x c] using hlt
  by_contra hnone
  have heq : Nat.primesLE ⌊x⌋₊ = Nat.primesLE ⌊c * x⌋₊ := by
    ext p
    rw [Nat.mem_primesLE, Nat.mem_primesLE, Nat.le_floor_iff hx.le,
      Nat.le_floor_iff (mul_pos hc₀ hx).le]
    exact ⟨fun ⟨hpx, hp⟩ => ⟨hpx.trans (le_mul_of_one_le_left hx.le hc.le), hp⟩,
      fun ⟨hpc, hp⟩ => ⟨le_of_not_gt (fun hxp => hnone ⟨p, hp, hxp.le, hpc⟩), hp⟩⟩
  apply hinc.ne
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, heq]

end Thresholds
