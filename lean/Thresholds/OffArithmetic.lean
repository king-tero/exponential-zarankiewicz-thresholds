import Thresholds.OffDefs

/-! The numerical comparison for three independent permutations. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Off

/-- After m = 1024 f the exponent difference is (2744 + 20396 (s - 2)) f. -/
private theorem exponent_gap {s m f : ℕ} (hs : 2 ≤ s) (hf : 0 < f) (hm : m = 1024*f) :
    (65*f + 64*s*f + (36*s+33)*(m-f))*3 < 64*(m-f) + (64*s-1)*m*2 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [hm, show 1024*f-f = 1023*f by omega, show 64*(2+a)-1 = 127+64*a by omega]
  nlinarith only [hf, Nat.zero_le (a*f)]

theorem shuffle_bound {s p M R m f : ℕ} (hs : 2 ≤ s) (hp : 4 ≤ p)
    (hM : 2*M = p^(64*s)) (hR : R = p^(36*s+33)) (hf : p^64 ≤ f) (hm : m = 1024*f)
    (hu : m ≤ p^65) :
    (m^f * M^f * R^(m-f))^3 < m.factorial * (M.descFactorial m)^2 := by
  have hp' : 0 < p := by omega
  have hM' : M ≤ p^(64*s) := by omega
  have hlarge : 2*p^(64*s-1) ≤ M := by
    have he : p^(64*s-1) * p = 2*M := by
      rw [← pow_succ, hM, show 64*s-1+1 = 64*s by omega]
    have hle := Nat.mul_le_mul_left (p^(64*s-1)) hp
    omega
  have hm' : m ≤ p^(64*s-1) := hu.trans (Nat.pow_le_pow_right hp' (by omega))
  have hd : (p^(64*s-1))^m ≤ M.descFactorial m := by
    refine le_trans ?_ (Nat.pow_sub_le_descFactorial M m)
    exact Nat.pow_le_pow_left (by omega) _
  have hfact : (p^64)^(m-f) ≤ m.factorial := by
    refine (Nat.pow_le_pow_left hf _).trans ?_
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos f)).trans
      (Nat.factorial_mul_pow_sub_le_factorial (by omega))
  rw [hR]
  calc
    _ ≤ ((p^65)^f * (p^(64*s))^f * (p^(36*s+33))^(m-f))^3 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hu _)
        (Nat.pow_le_pow_left hM' _)) le_rfl) _
    _ < (p^64)^(m-f) * ((p^(64*s-1))^m)^2 := by
      simp only [← pow_mul, ← pow_add]
      exact Nat.pow_lt_pow_right (by omega) (exponent_gap hs ((Nat.pow_pos hp').trans_le hf) hm)
    _ ≤ _ := Nat.mul_le_mul hfact (Nat.pow_le_pow_left hd _)

end Thresholds.Off
