import Thresholds.AppExtremal

/-! Choosing a multiplicity uniformly for all forbidden sizes up to the host order. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App

open Real

theorem density_choice {d S : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ S) (L H e : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ {t n : ℕ}, T ≤ t → t ≤ n →
      ∃ h : ℕ, H ≤ h ∧ h^S ≤ n/d ∧ h^S * L < t ∧
        c * (t : ℝ)^((e : ℝ)/S) ≤ (h : ℝ)^e := by
  let M := L + d + 1
  let C := 2^S * M
  have hM : 0 < M := Nat.succ_pos _
  have hC : 0 < C := by unfold C; positivity
  refine ⟨((C : ℝ)^((e : ℝ)/S))⁻¹, by positivity, (H+1)^S * M, ?_⟩
  intro t n ht htn
  let P (j : ℕ) := j^S * M ≤ t
  let h := Nat.findGreatest P t
  have hle (j : ℕ) (hj : P j) : j ≤ t :=
    (Nat.le_self_pow (by omega : S ≠ 0) j).trans ((Nat.le_mul_of_pos_right _ hM).trans hj)
  have hlo : H+1 ≤ h := Nat.le_findGreatest (P := P) (hle _ ht) ht
  have hh : 0 < h := by omega
  have hbound : h^S * M ≤ t := Nat.findGreatest_spec (P := P) (hle _ ht) ht
  have hnext : t < (h+1)^S * M := by
    by_contra! hj
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self h) (hle _ hj) hj
  refine ⟨h, by omega, ?_, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
    exact (Nat.mul_le_mul_left _ (by unfold M; omega : d ≤ M)).trans (hbound.trans htn)
  · exact (Nat.mul_lt_mul_of_pos_left (by unfold M; omega : L < M) (by positivity)).trans_le hbound
  · have htC : t ≤ C * h^S := by
      calc
        t ≤ (h+1)^S * M := hnext.le
        _ ≤ (2*h)^S * M := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        _ = C * h^S := by rw [Nat.mul_pow, mul_right_comm]
    rw [inv_mul_le_iff₀ (by positivity)]
    calc
      _ ≤ ((C : ℝ) * (h : ℝ)^S)^((e : ℝ)/S) :=
        rpow_le_rpow (by positivity) (by exact_mod_cast htC) (by positivity)
      _ = _ := by
        rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast_mul (by positivity),
          mul_div_cancel₀ _ (by positivity : (S : ℝ) ≠ 0), rpow_natCast]

end Thresholds.App
