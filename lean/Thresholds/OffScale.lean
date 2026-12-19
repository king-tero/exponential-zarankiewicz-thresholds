import Thresholds.OffDefs

/-! Interpolating the dyadic construction between successive sample sizes. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Off

open Filter

def drawSize (s j : ℕ) := 2^18 * s * j * (2^j)^64

def drawOrder (s j : ℕ) := (2^j)^(64*s) / 2

theorem draw_upper (s : ℕ) : ∀ᶠ j : ℕ in atTop, drawSize s j ≤ (2^j)^65 := by
  filter_upwards [eventually_ge_atTop (2 * (2^18 * s) + 1)] with j hj
  have h : 2^18 * s * j ≤ 2^j := by
    refine le_trans ?_ (Nat.choose_le_two_pow j 2)
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    calc
      _ = j * (2 * (2^18 * s)) := by ring
      _ ≤ j * (j - 1) := Nat.mul_le_mul_left _ (by omega)
  unfold drawSize
  rw [show 65 = 1 + 64 by decide, pow_add, pow_one]
  exact Nat.mul_le_mul_right _ h

theorem witness_extend {k m n s t N : ℕ} (hm : m ≤ n)
    (hw : witness k m s t N) : witness k n s t N := by
  obtain ⟨G, hG, h⟩ := hw
  exact ⟨G, hG, fun f hf => h ((Fin.castLEEmb hm).trans f)
    (fun i p q => hf i (Fin.castLE hm p) (Fin.castLE hm q))⟩

private theorem index_le_draw {s : ℕ} (hs : 2 ≤ s) (j : ℕ) : j ≤ drawSize s j := by
  unfold drawSize
  exact (Nat.le_mul_of_pos_left j (by positivity : 0 < 2^18 * s)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

private theorem draw_interval {s n j₀ : ℕ} (hs : 2 ≤ s) (hn : drawSize s j₀ ≤ n) :
    ∃ j ≥ j₀, drawSize s j ≤ n ∧ n < drawSize s (j+1) := by
  let P (j : ℕ) := drawSize s j ≤ n
  let j := Nat.findGreatest P n
  have h₀ := (index_le_draw hs j₀).trans hn
  refine ⟨j, Nat.le_findGreatest (P := P) h₀ hn, Nat.findGreatest_spec (P := P) h₀ hn, ?_⟩
  by_contra! h
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self j)
    ((index_le_draw hs (j+1)).trans h) h

private theorem draw_ratio {s j n : ℕ} (hs : 2 ≤ s) (hj : 1 ≤ j)
    (hlo : drawSize s j ≤ n) (hhi : n < drawSize s (j+1)) :
    Real.log 2 / (2^83 * (s : ℝ)) * ((n : ℝ) / Real.log n) ≤ ((2 : ℝ)^j)^64 := by
  have hq : 2^j ≤ n := by
    refine le_trans ?_ hlo
    exact (Nat.le_self_pow (by decide : 64 ≠ 0) (2^j)).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^18 * s * j))
  have hn : (1 : ℝ) < n := by
    have h2 : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
    exact_mod_cast (show 1 < n from h2.trans hq)
  have hlog := Real.log_pos hn
  have hl : (j : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hq)
  have hu : (n : ℝ) ≤ 2^83 * s * j * ((2 : ℝ)^j)^64 := by
    suffices n ≤ 2^83 * s * j * (2^j)^64 by exact_mod_cast this
    calc
      n ≤ drawSize s (j+1) := hhi.le
      _ ≤ 2^18 * s * (2*j) * (2^(j+1))^64 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 2^83 * s * j * (2^j)^64 := by rw [pow_succ 2 j, mul_pow]; ring
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  calc
    _ ≤ Real.log 2 * (2^83 * s * j * ((2 : ℝ)^j)^64) :=
      mul_le_mul_of_nonneg_left hu (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    _ = ((2 : ℝ)^j)^64 * (2^83 * s * (j * Real.log 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity))
      (by positivity)

theorem draw_order_eq {s j : ℕ} (hs : 2 ≤ s) (hj : 1 ≤ j) :
    2 * drawOrder s j = ((2^j)^64)^s := by
  have hd : 2 ∣ (2^j)^(64*s) :=
    (dvd_pow_self (2 : ℕ) (by omega : j ≠ 0)).trans (dvd_pow_self _ (by positivity))
  rw [← pow_mul]
  exact Nat.mul_div_cancel' hd

theorem subsequence {k s t : ℕ} (hs : 2 ≤ s)
    (h : ∀ᶠ j : ℕ in atTop, witness k (drawSize s j) s t (drawOrder s j)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ M : ℕ,
      c * ((n : ℝ) / Real.log (n : ℝ))^s ≤ M ∧ witness k n s t M := by
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨(Real.log 2 / (2^83 * (s : ℝ)))^s / 2, by positivity, ?_⟩
  obtain ⟨j₀, h₀⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  filter_upwards [eventually_ge_atTop (drawSize s j₀)] with n hn
  obtain ⟨j, hj₀, hlo, hhi⟩ := draw_interval hs hn
  obtain ⟨hw, hj⟩ := h₀ j hj₀
  refine ⟨drawOrder s j, ?_, witness_extend hlo hw⟩
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hj.trans ((index_le_draw hs j).trans hlo))
  have horder : 2 * (drawOrder s j : ℝ) = (((2 : ℝ)^j)^64)^s := by
    exact_mod_cast draw_order_eq hs hj
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    mul_comm (drawOrder s j : ℝ), horder, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (draw_ratio hs hj hlo hhi) s

end Thresholds.Off
