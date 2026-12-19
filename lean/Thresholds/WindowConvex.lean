import Thresholds.WindowDefs

/-! Combining complementary column ranges and normalizing the leading factor. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window

variable {K Z L H N p E F ε : ℝ} {a b : ℕ}

theorem convex_total (ha : 1 ≤ a) (hp : 1 ≤ p) (hK : 0 ≤ K) (hZ : 0 ≤ Z)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hN : 0 < N) (hc : L+H = N) (he : 0 ≤ ε) (her : E+F ≤ ε) :
    Z^b*N^a*((H/N)^p + E) + (K*L^a + F*Z^b*N^a) ≤ (1+ε)*max K (Z^b)*N^a := by
  have hsplit : (H/N)^p + (L/N)^a ≤ 1 := by
    have h₁ := Real.rpow_le_self_of_le_one (div_nonneg hH hN.le)
      ((div_le_one hN).mpr (by linarith)) hp
    have h₂ := pow_le_of_le_one (div_nonneg hL hN.le)
      ((div_le_one hN).mpr (by linarith)) (Nat.ne_of_gt ha)
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [← add_div, add_comm, hc, div_self hN.ne']
  let M := max K (Z^b)
  have hk : K ≤ M := le_max_left _ _
  have hz : Z^b ≤ M := le_max_right _ _
  calc
    _ = ((H/N)^p*Z^b + (L/N)^a*K + (E+F)*Z^b)*N^a := by
      rw [show L^a = (L/N)^a*N^a by rw [← mul_pow, div_mul_cancel₀ _ hN.ne']]
      ring
    _ ≤ ((H/N)^p*M + (L/N)^a*M + ε*M)*N^a := by
      refine mul_le_mul_of_nonneg_right (add_le_add (add_le_add ?_ ?_) ?_) (by positivity)
      · exact mul_le_mul_of_nonneg_left hz (by positivity)
      · exact mul_le_mul_of_nonneg_left hk (by positivity)
      · exact mul_le_mul her hz (pow_nonneg hZ _) he
    _ ≤ _ := by
      rw [← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add_left hsplit ε) (hK.trans hk)) (by positivity)

theorem normalize {s : ℕ} (hs : 1 ≤ s) (hb : b < s) (hx : 0 ≤ H)
    (hz : Z = max 1 (H^((a : ℝ)/s))) :
    max (((s-1).descFactorial b) : ℝ) (Z^b) =
      max (((s-1).descFactorial b) : ℝ) (H^(((a : ℝ)*b)/s)) := by
  have hd : (1 : ℝ) ≤ ((s-1).descFactorial b : ℝ) := by
    exact_mod_cast (show 1 ≤ (s-1).descFactorial b from Nat.descFactorial_pos.mpr (by omega))
  rw [show (a : ℝ)*b/s = (a : ℝ)/s*b by ring, Real.rpow_mul_natCast hx, hz]
  rcases le_total (H^((a : ℝ)/s)) 1 with h | h
  · rw [max_eq_left h, one_pow, max_eq_left hd,
      max_eq_left ((pow_le_one₀ (Real.rpow_nonneg hx _) h).trans hd)]
  · rw [max_eq_right h]

end Thresholds.Window
