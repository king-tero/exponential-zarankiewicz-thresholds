import Thresholds.SidedDefs

/-! Cost of the union over the ordered rows and their prescribed values. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Sided

variable {q s m T w : ℕ}

private theorem small_scales (hs : 2 ≤ s) (ht : 8 ≤ T) :
    scaleU s T ≤ 3*T/4 ∧ scaleV T ≤ (T+1)/2 := by
  constructor
  · have h : 3*T ≤ (3*T/4)^2 := by
      have hsq := Nat.pow_le_pow_left (show 5*T ≤ 8*(3*T/4) by omega) 2
      rw [mul_pow, mul_pow] at hsq
      nlinarith
    have h' : 6*T ≤ (3*T/4)^2*s := by
      have := Nat.mul_le_mul h hs
      omega
    apply Nat.ceil_le.mpr
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    exact_mod_cast h'
  · apply scaleV_le_iff.mpr
    have h := Nat.pow_le_pow_left (show T ≤ 2*((T+1)/2) by omega) 4
    rw [mul_pow] at h
    have hc := Nat.mul_le_mul_right T (Nat.pow_le_pow_left ht 3)
    rw [← pow_succ, show 3 + 1 = 4 by rfl] at hc
    omega

private theorem square_bound (ht : 8 ≤ T) : T^2 ≤ 2^T := by
  induction T, ht using Nat.le_induction with
  | base => decide
  | succ T ht ih =>
    rw [pow_succ 2 T]
    nlinarith

private theorem local_factor (hs : 2 ≤ s) (hT : 2*s^2 ≤ T) (hw : w = Geo.extra s T 0) :
    8*s^2 * (1 + (s+w) * 4^(s+w) * degreeProduct T w) ≤ 2^(10*T) := by
  have ht : 8 ≤ T := by nlinarith
  have hst : 4*s ≤ T := by nlinarith
  obtain ⟨hu, hv⟩ := small_scales hs ht
  simp only [Geo.extra, ite_true] at hw
  have hsq := square_bound ht
  have hb : s+w ≤ 2^T := (show s+w ≤ 2*T by omega).trans
    ((show 2*T ≤ T^2 by nlinarith).trans hsq)
  have hd : degreeProduct T w ≤ 2^(2*w + 3*scaleV T) * 2^T :=
    (terminal_product_bound (by omega : 4 ≤ T) (scaleV_fourth T)
      (show scaleV T ≤ w by omega)).trans (Nat.mul_le_mul_left _ hsq)
  let E := T + 2*(s+w) + (2*w + 3*scaleV T + T)
  have hc : (s+w) * 4^(s+w) * degreeProduct T w ≤ 2^E := by
    calc
      _ ≤ 2^T * (2^2)^(s+w) * (2^(2*w + 3*scaleV T) * 2^T) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hb) hd
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  have hk : 8*s^2 ≤ 2^(2*s+3) := by
    rw [pow_add, mul_comm 2 s, pow_mul, mul_comm _ (2^3)]
    exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)
  have he : 2*s+3 + (E+1) ≤ 10*T := by
    unfold E
    by_cases hlarge : 15 ≤ T
    · omega
    have hs' : s = 2 := by nlinarith
    have hsmall : T ≤ 14 := by omega
    interval_cases T <;> omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  rw [pow_add 2 (2*s+3) (E+1), pow_succ 2 E]
  exact Nat.mul_le_mul hk (by have := Nat.two_pow_pos E; omega)

private theorem pattern_factor (hs : 2 ≤ s) (hT : 2*s^2 ≤ T) (hw : w = Geo.extra s T 0) :
    2 * (1 + (s+w) * 4^(s+w) * degreeProduct T w) ≤ 2^(10*T) :=
  (Nat.mul_le_mul_right _ (by nlinarith : 2 ≤ 8*s^2)).trans (local_factor hs hT hw)

/-- A factor bounded by 2^(dT) costs at most q^(T/4) when q ≥ 2^(4d). -/
private theorem weighted_cost {d K : ℕ} {z : ℝ} (hq : 2^(4*d) ≤ q) (hs : 2 ≤ s)
    (hT : 2*s^2 ≤ T)
    (hK : K * (1 + (s+w) * 4^(s+w) * degreeProduct T w) ≤ 2^(d*T))
    (hz : 0 ≤ z) (hm : z ≤ (q : ℝ)^((T : ℝ)/2)) :
    (K : ℝ) * z * (q : ℝ)^s * Geo.failure q (s+w) w T ≤ 1 := by
  have hq₁ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr ((Nat.two_pow_pos _).trans_le hq)
  have hq₀ : (0 : ℝ) < q := zero_lt_one.trans_le hq₁
  have hc : (K : ℝ) * (1 + ((s+w : ℕ) : ℝ) * 4^(s+w) * degreeProduct T w) ≤
      (q : ℝ)^((T : ℝ)/4) := by
    calc
      _ ≤ (2 : ℝ)^(d*T) := by exact_mod_cast hK
      _ = ((2 : ℝ)^(4*d))^((T : ℝ)/4) := by
        rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq) (by positivity)
  have hf : (K : ℝ) * Geo.failure q (s+w) w T ≤
      (q : ℝ)^((T : ℝ)/4) * (q : ℝ)^(-(T : ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [Geo.failure, mul_assoc (K : ℝ), add_mul, one_mul]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) T]
  rw [mul_assoc (K : ℝ) z, mul_comm (K : ℝ), mul_assoc]
  refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ z * (q : ℝ)^s)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ (q : ℝ)^s)) (by positivity)).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_add hq₀, ← Real.rpow_add hq₀, ← Real.rpow_add hq₀]
  have hst : 4*(s : ℝ) ≤ T := by exact_mod_cast (by nlinarith : 4*s ≤ T)
  exact Real.rpow_le_one_of_one_le_of_nonpos hq₁ (by linarith)

theorem pattern_cost_forty (hq : 2^40 ≤ q) (hs : 2 ≤ s) (hT : 2*s^2 ≤ T)
    (hw : w = Geo.extra s T 0) (hm : (m : ℝ) ≤ (q : ℝ)^((T : ℝ)/2)) :
    (m : ℝ) * (q : ℝ)^s * Geo.failure q (s+w) w T ≤ 1/2 := by
  rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2), ← mul_assoc, ← mul_assoc]
  simpa only [Nat.cast_ofNat] using
    weighted_cost (d := 10) hq hs hT (pattern_factor hs hT hw) (Nat.cast_nonneg _) hm

theorem local_cost {q s T w : ℕ} {z : ℝ} (hq : 2^40 ≤ q) (hs : 2 ≤ s) (hT : 2*s^2 ≤ T)
    (hw : w = Geo.extra s T 0) (hz : 0 ≤ z) (hm : z ≤ (q : ℝ)^((T : ℝ)/2)) :
    8 * (s : ℝ)^2 * z * (q : ℝ)^s * Geo.failure q (s+w) w T ≤ 1 := by
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    weighted_cost (d := 10) hq hs hT (local_factor hs hT hw) hz hm

end Thresholds.Sided
