import Thresholds.OffFinite
import Thresholds.OffScale
import Thresholds.OffRadius
import Thresholds.OffDecay
import Thresholds.OffDensity
import Thresholds.OffContainer
import Thresholds.OffArithmetic
import Thresholds.OffShuffle

/-! The lower bound, with one argument for every s ≥ 2. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Off

open Filter

variable {k s t j : ℕ}

private theorem sample (hs : 2 ≤ s) (hk : 3 ≤ k) (hj : 10 ≤ j)
    (hu : drawSize s j ≤ (2^j)^65)
    (hc : controlled ((2^j)^64) (drawOrder s j) s t) :
    witness k (drawSize s j) s t (drawOrder s j) := by
  let p := 2^j
  let q := p^64
  let M := drawOrder s j
  let R := p^(36*s+33)
  let f := 256*s*j*q
  let m := drawSize s j
  have hp : 2^10 ≤ p := Nat.pow_le_pow_right (by decide) hj
  have hq : 0 < q := by unfold q p; positivity
  have hM : 2*M = p^(64*s) := (draw_order_eq hs (by omega : 1 ≤ j)).trans
    (pow_mul p 64 s).symm
  have hR : 2 ≤ R := le_trans (show 2 ≤ p by omega) (Nat.le_self_pow (by omega) p)
  have hf : p^64 ≤ f := Nat.le_mul_of_pos_left _ (by positivity)
  have hm : m = 1024*f := by unfold m drawSize f q p; ring
  obtain ⟨G,hG,dG,htrace⟩ := hc
  have hden : dense G q R := dense_of_trace G hq hR
    ((mul_le_mul_of_nonneg_left htrace (by positivity)).trans_lt
      (radius hp rfl (show M ≤ p^(64*s) by omega) rfl))
  have hcont := container_count hden hq (by omega) (show f ≤ m by omega)
  rw [Fintype.card_fin] at hcont
  have hcount := hcont ((shrink hq (show M ≤ (2^j)^(64*s) by change M ≤ p^(64*s); omega)
    (rfl : f = 256*s*j*q)).trans (by exact_mod_cast (show 1 ≤ R by omega)))
  apply shuffle hk hG
  exact (Nat.pow_le_pow_left hcount 3).trans_lt (shuffle_bound hs (by omega : 4 ≤ p)
    hM rfl hf hm hu)

theorem lower (hs : 2 ≤ s) (hk : 3 ≤ k) (ht : ordinaryWidth s < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ M : ℕ,
      c * ((n:ℝ) / Real.log n)^s ≤ M ∧ witness k n s t M := by
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 (controlled_graph hs ht)
  apply subsequence hs
  filter_upwards [eventually_ge_atTop 10, eventually_ge_atTop Q, draw_upper s] with j hj hq hu
  have hp : 2 ≤ (2^j)^64 := le_trans (Nat.le_self_pow (by omega : j ≠ 0) 2)
    (Nat.le_self_pow (by decide) _)
  have hprime : IsPrimePow ((2^j)^64) :=
    ⟨2, j*64, Nat.prime_iff.mp Nat.prime_two, by positivity, pow_mul _ _ _⟩
  have hbig : Q ≤ (2^j)^64 := hq.trans ((Nat.lt_two_pow_self (n := j)).le.trans
    (Nat.le_self_pow (by decide) _))
  have hM := draw_order_eq hs (show 1 ≤ j by omega)
  refine sample hs hk hj hu (hQ _ hbig hprime _ ?_ hM.le)
  have h : 2 * (2^j)^64 ≤ ((2^j)^64)^s := calc
    _ ≤ (2^j)^64 * (2^j)^64 := Nat.mul_le_mul_right _ hp
    _ ≤ _ := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) hs
  omega

end Thresholds.Off

