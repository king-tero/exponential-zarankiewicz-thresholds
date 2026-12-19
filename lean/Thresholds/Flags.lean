import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real exponent calculations in Lemma 9. Here `D` denotes the paper's `D₀`. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds

noncomputable section

/-- The saving in the flag count before using the estimate on Δ. -/
def flagJ (k A H z j : ℝ) : ℝ :=
  (k - j) * H / 2 + z * A - z ^ 2 / 2 + j ^ 2 / 2

/-- Equation (11) on the whole real region, including its boundary. -/
theorem flag_saving {D k A H z j : ℝ}
    (hD : 0 < D) (hDim : D = k + A) (hH : 0 ≤ H) (hj : 0 ≤ j)
    (hjk : j ≤ k) (hjz : j ≤ z) (hr : z - j ≤ A) (hHz : H + z ≤ D) :
    (H + z) / (2 * D) * A * min k A ≤ flagJ k A H z j := by
  have hk := hj.trans hjk
  have hz := hj.trans hjz
  have hr₀ := sub_nonneg.mpr hjz
  have hA := hr₀.trans hr
  have hv := sub_nonneg.mpr hr
  have hkD : k ≤ D := by linarith only [hDim, hA]
  have hvD : A - (z - j) ≤ D := by linarith only [hDim, hk, hr₀]
  have hHk : H + k ≤ 2 * D := by linarith only [hHz, hz, hkD]
  have hsum := add_nonneg hH hz
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * D)]
  unfold flagJ
  -- Split A into r = z - j and v = A - r. Pay the v part with k, the r part with A.
  linarith only [
    mul_le_mul_of_nonneg_right hvD (mul_nonneg (sub_nonneg.mpr hjk) hH),
    mul_le_mul_of_nonneg_right hHk (mul_nonneg hj hv),
    mul_le_mul_of_nonneg_right hkD (mul_nonneg hr₀ hv),
    mul_le_mul_of_nonneg_right hHz (mul_nonneg hr₀ hA),
    mul_le_mul_of_nonneg_right (min_le_left k A) (mul_nonneg hsum hv),
    mul_le_mul_of_nonneg_right (min_le_right k A) (mul_nonneg hsum hr₀)]

/-- The rate of loss when the estimate for H + z has an additive error. -/
theorem flag_rate {D k A : ℝ} (hD : 0 < D) (hDim : D = k + A)
    (hk : 0 ≤ k) (hA : 0 ≤ A) :
    0 ≤ A * min k A / (2 * D) ∧ A * min k A / (2 * D) ≤ D / 8 := by
  refine ⟨div_nonneg (mul_nonneg hA (le_min hk hA)) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < 2 * D), hDim]
  linarith only [sq_nonneg (k - A), mul_le_mul_of_nonneg_left (min_le_left k A) hA]

/-- Transfer (11) to the positive part in the flag bound, with arbitrary error ρ. -/
theorem flag_region_loss {D k A H z j Δ ε ρ : ℝ}
    (hD : 0 < D) (hDim : D = k + A) (hH : 0 ≤ H) (hj : 0 ≤ j)
    (hjk : j ≤ k) (hjz : j ≤ z) (hr : z - j ≤ A) (hHz : H + z ≤ D)
    (hρ : 0 ≤ ρ) (hΔ : Δ ≤ H + z + 3 * ε + ρ) :
    max (Δ - 3 * ε) 0 / (2 * D) * A * min k A ≤ flagJ k A H z j + ρ * D / 8 := by
  have hsave := flag_saving hD hDim hH hj hjk hjz hr hHz
  obtain ⟨hrate, hcap⟩ := flag_rate hD hDim (hj.trans hjk) ((sub_nonneg.mpr hjz).trans hr)
  have hmax : max (Δ - 3 * ε) 0 ≤ H + z + ρ :=
    max_le (by linarith only [hΔ]) (add_nonneg (add_nonneg hH (hj.trans hjz)) hρ)
  rw [show (H + z) / (2 * D) * A * min k A =
      (H + z) * (A * min k A / (2 * D)) by ring] at hsave
  rw [show max (Δ - 3 * ε) 0 / (2 * D) * A * min k A =
      max (Δ - 3 * ε) 0 * (A * min k A / (2 * D)) by ring]
  linarith only [hsave, mul_le_mul_of_nonneg_right hmax hrate, mul_le_mul_of_nonneg_left hcap hρ]

/-- Cost of a prescribed intersection followed by the rest of the subspace. -/
def flagSupport (k j z B : ℝ) : ℝ :=
  j * (z - j) + (k - j) * (B - k)

/-- The two dimension substitutions together with the lift from U' to U. -/
theorem flag_dimension_loss {k k' j j' z B : ℝ} (l : ℝ)
    (hj : 0 ≤ j) (hsub : j' ≤ j) (hjz : j ≤ z)
    (hcodim : j - j' ≤ k - k') (hB : k' ≤ B) :
    flagSupport k' j' z B + (l - k) * (k - k') ≤
      flagSupport k j z B + l * (k - k') := by
  unfold flagSupport
  linarith only [
    mul_nonneg (sub_nonneg.mpr hcodim) (add_nonneg (sub_nonneg.mpr hB) hj),
    mul_nonneg (sub_nonneg.mpr hsub) (sub_nonneg.mpr (hsub.trans hjz))]

/-- The exponent in the bound for i-dimensional totally isotropic subspaces. -/
def flagIsotropic (m i : ℝ) : ℝ :=
  i * m - 3 * i ^ 2 / 2 - i / 2

theorem flag_isotropic_loss {D t ε : ℝ} (hε : 0 ≤ ε) (hi : ε ≤ t) (ht : t ≤ D) :
    flagIsotropic (2 * t) (t - ε) ≤ t ^ 2 / 2 + D * ε := by
  unfold flagIsotropic
  linarith only [mul_le_mul_of_nonneg_right ht hε, sq_nonneg ε, hi]

/-- Collect the costs of the intersection, the support and the extension. -/
theorem flag_identity {D k A : ℝ} (hDim : D = k + A) (H z j ε : ℝ) :
    2 * D * ε + flagSupport k j z (D - H / 2) + ((A - z + j) ^ 2 / 2 + D * ε) =
      k * A + A ^ 2 / 2 + 3 * D * ε - flagJ k A H z j := by
  rw [hDim]
  unfold flagSupport flagJ
  ring

/-- The clipped floors defining H and z₀ are feasible in dimension N = dim N₁.
The paper uses σ = 4√l. -/
theorem flag_floor_region {D H₀ Δ ε σ N : ℝ}
    (hD : 0 ≤ D) (hH₀ : 0 ≤ H₀) (hε : 0 ≤ ε) (hΔ : Δ ≤ D + ε)
    (hσ : 1 ≤ σ) (hN : 0 ≤ N) (hsize : Δ - H₀ - σ ≤ N) :
    let H := min H₀ (max 0 (⌊Δ - ε⌋ : ℝ))
    let z₀ := max 0 (⌊Δ - ε - H - σ⌋ : ℝ)
    0 ≤ H ∧ z₀ ≤ N ∧ H + z₀ ≤ D ∧ Δ ≤ H + z₀ + ε + (σ + 1) := by
  intro H z₀
  have hHD : H ≤ D := (min_le_right _ _).trans
    (max_le hD ((Int.floor_le (Δ - ε)).trans (by linarith only [hΔ])))
  have hfloor := Int.floor_le (Δ - ε - H - σ)
  refine ⟨le_min hH₀ (le_max_left _ _), max_le hN ?_, ?_, ?_⟩
  · rcases le_total H₀ (max 0 (⌊Δ - ε⌋ : ℝ)) with h | h
    · have hh : H = H₀ := min_eq_left h
      linarith only [hh, hε, hfloor, hsize]
    · have hh : (⌊Δ - ε⌋ : ℝ) ≤ H := (le_max_right _ _).trans (min_eq_right h).ge
      linarith only [hh, Int.lt_floor_add_one (Δ - ε), hfloor, hσ, hN]
  · have hz₀ : z₀ ≤ D - H :=
      max_le (by linarith only [hHD]) (by linarith only [hfloor, hΔ, hσ])
    linarith only [hz₀]
  · have hz₀ : (⌊Δ - ε - H - σ⌋ : ℝ) ≤ z₀ := le_max_right _ _
    linarith only [hz₀, Int.lt_floor_add_one (Δ - ε - H - σ)]

/-- Assemble all dimension-dependent exponents before paying for compression records
and constant factors. The clipped floors give ρ = 4√l + 1. -/
theorem flag_exponent_bound {D k k' A H z₀ z j j' Δ ε ρ : ℝ} (l : ℝ)
    (hD : 0 < D) (hDim : D = k + A) (hH : 0 ≤ H) (hHz : H + z₀ ≤ D)
    (hj : 0 ≤ j) (hjk : j ≤ k) (hjz : j ≤ z) (hr : z - j ≤ A - ε)
    (hz : z ≤ z₀) (hcut : z₀ - 2 * ε ≤ z) (hρ : 0 ≤ ρ) (hΔ : Δ ≤ H + z₀ + ε + ρ)
    (hsub : j' ≤ j) (hcodim : j - j' ≤ k - k') (hB : k' ≤ D - H / 2) :
    z * (z₀ - z) + flagSupport k' j' z (D - H / 2) + (l - k) * (k - k') +
        flagIsotropic (2 * (A - z + j)) (A - z + j - ε) ≤
      k * A + A ^ 2 / 2 + 3 * D * ε - max (Δ - 3 * ε) 0 / (2 * D) * A * min k A +
        l * (k - k') + ρ * D / 8 := by
  have hε : 0 ≤ ε := by linarith only [hz, hcut]
  have hcost : z * (z₀ - z) ≤ D * (2 * ε) :=
    mul_le_mul (by linarith only [hHz, hH, hz]) (by linarith only [hcut])
      (sub_nonneg.mpr hz) hD.le
  have hiso := flag_isotropic_loss (D := D) (t := A - z + j) hε
    (by linarith only [hr]) (by linarith only [hDim, hj, hjk, hjz])
  have hsave := flag_region_loss (ε := ε) (Δ := Δ) hD hDim hH hj hjk hjz
    (by linarith only [hr, hε]) (by linarith only [hHz, hz]) hρ
    (by linarith only [hΔ, hcut])
  linarith only [hcost, hiso, hsave, flag_dimension_loss l hj hsub hjz hcodim hB,
    flag_identity hDim H z j ε]

/-- Nonnegativity used when the crude count for short tuples replaces compression. -/
theorem flag_main_nonneg {D k A ε Δ : ℝ}
    (hD : 0 < D) (hk : 0 ≤ k) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hΔ : Δ ≤ D + ε) :
    0 ≤ k * A + A ^ 2 / 2 + 3 * D * ε - max (Δ - 3 * ε) 0 / (2 * D) * A * min k A := by
  have hfrac : max (Δ - 3 * ε) 0 / (2 * D) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * D)]
    exact max_le (by linarith only [hΔ, hε]) (by linarith only [hD])
  linarith only [mul_nonneg hk hA, mul_nonneg hD.le hε,
    mul_le_mul_of_nonneg_right hfrac (mul_nonneg hA (le_min hk hA)),
    mul_le_mul_of_nonneg_left (min_le_right k A) hA]

/-- The integer sample size p in the compression lemma, cast to the exponent field. -/
def flagSample (l : ℕ) : ℝ := ⌈Real.sqrt ((l : ℝ) + 2)⌉₊

/-- For integral lengths the constant 1.1 is attained at l = 100. -/
theorem flag_sample_le {l : ℕ} (hl : 100 ≤ l) :
    flagSample l ≤ 11 / 10 * Real.sqrt l := by
  have hl' : (100 : ℝ) ≤ l := by exact_mod_cast hl
  have h10 : 10 ≤ Real.sqrt l := Real.le_sqrt_of_sq_le (by linarith only [hl'])
  unfold flagSample
  by_cases h : l ≤ 119
  · have h' : (l : ℝ) ≤ 119 := by exact_mod_cast h
    have hceil : ⌈Real.sqrt ((l : ℝ) + 2)⌉₊ ≤ 11 := by
      apply Nat.ceil_le.mpr
      norm_num
      exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [h'])
    have hbound : (⌈Real.sqrt ((l : ℝ) + 2)⌉₊ : ℝ) ≤ 11 := by exact_mod_cast hceil
    linarith only [hbound, h10]
  · have h120 : (120 : ℝ) ≤ l := by exact_mod_cast Nat.lt_of_not_ge h
    have hs : Real.sqrt ((l : ℝ) + 2) ≤ 11 / 10 * Real.sqrt l - 1 := by
      apply (Real.sqrt_le_left (by linarith only [h10])).mpr
      linarith only [Real.sq_sqrt (Nat.cast_nonneg l), sq_nonneg (Real.sqrt l - 10), h120]
    linarith only [hs, Nat.ceil_lt_add_one (Real.sqrt_nonneg ((l : ℝ) + 2))]

private theorem flag_log_128 : Real.log 128 = 7 * Real.log 2 := by
  rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
  norm_num

/-- Bound the five integer parameters using the tangent to log at 128. -/
theorem flag_parameter_bits {l : ℝ} (hl : 100 ≤ l) :
    Real.logb 2 (l + 1) ≤ 7 / 100 * l := by
  have hlog : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith only [h]
  have hp : 0 < l + 1 := by linarith only [hl]
  have ht := Real.log_le_sub_one_of_pos (show 0 < (l + 1) / 128 by positivity)
  rw [Real.log_div hp.ne' (by norm_num), flag_log_128] at ht
  rw [Real.logb, div_le_iff₀ (by linarith only [hlog] : 0 < Real.log 2)]
  linarith only [ht, hl, mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hl)]

/-- Supports, the recorded vector, integer parameters, Gaussians and isotropic bases. -/
def flagPrefactor (l q : ℝ) : ℝ :=
  2 ^ l * q ^ l * (l + 1) ^ 5 * 4 ^ 4 * 2 ^ (l / 2 + 2)

theorem flag_prefactor_log {l q : ℝ} (hl : 100 ≤ l) (hq : 128 ≤ q) :
    Real.logb q (flagPrefactor l q) ≤ 32 / 25 * l := by
  have hq' : 1 < q := by linarith only [hq]
  have hq₀ : 0 < q := by linarith only [hq]
  have hl₀ : 0 ≤ l := by linarith only [hl]
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h7 := Real.log_le_log (by norm_num) hq
  rw [flag_log_128] at h7
  have hbits := flag_parameter_bits hl
  rw [Real.logb, div_le_iff₀ h2] at hbits
  rw [Real.logb, div_le_iff₀ (Real.log_pos hq')]
  unfold flagPrefactor
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_rpow (by norm_num), Real.log_rpow hq₀, Real.log_pow, Real.log_pow,
    Real.log_rpow (by norm_num), h4]
  norm_num
  linarith only [hbits, mul_le_mul_of_nonneg_left h7 hl₀,
    mul_le_mul_of_nonneg_right hl h2.le, h2]

theorem flag_prefactor_le {l q : ℝ} (hl : 100 ≤ l) (hq : 128 ≤ q) :
    flagPrefactor l q ≤ q ^ (32 / 25 * l) := by
  have hq₀ : 0 < q := by linarith only [hq]
  have hl₀ : 0 ≤ l := by linarith only [hl]
  exact (Real.logb_le_iff_le_rpow (by linarith only [hq])
    (by unfold flagPrefactor; positivity)).mp (flag_prefactor_log hl hq)

private theorem flag_sample_add {l : ℕ} (hl : 100 ≤ l) :
    flagSample l ≤ Real.sqrt l + 11 / 10 := by
  have hl' : (100 : ℝ) ≤ l := by exact_mod_cast hl
  have h10 : 10 ≤ Real.sqrt l := Real.le_sqrt_of_sq_le (by linarith only [hl'])
  have hs : Real.sqrt ((l : ℝ) + 2) ≤ Real.sqrt l + 1 / 10 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    linarith only [Real.sq_sqrt (Nat.cast_nonneg l), h10]
  unfold flagSample
  linarith only [hs, Nat.ceil_lt_add_one (Real.sqrt_nonneg ((l : ℝ) + 2))]

/-- Retaining the two strict rank losses and both bounds on p gives 9 in place of 9.6. -/
theorem flag_numeric_loss {l : ℕ} {q ν : ℝ} (hl : 100 ≤ l) (hq : 128 ≤ q)
    (hν : ν ≤ 4 * flagSample l - 2) :
    l * ν + (4 * Real.sqrt l + 1) * (l / 2) / 8 + 4 * flagSample l * l +
        Real.logb q (flagPrefactor l q) ≤ 9 * l * Real.sqrt l := by
  have hl' : (100 : ℝ) ≤ l := by exact_mod_cast hl
  have hl₀ : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  -- Weight the multiplicative and additive bounds on p by 15/16 and 1/16.
  linarith only [mul_le_mul_of_nonneg_left hν hl₀, flag_prefactor_log hl' hq,
    mul_le_mul_of_nonneg_left (flag_sample_le hl) hl₀,
    mul_le_mul_of_nonneg_left (flag_sample_add hl) hl₀, hl₀]

/-- Explicit long-tuple exponent for Lemma 9, from all the individual costs.
Here D is half the tuple length and the residue ρ includes one unit for the floor. -/
theorem flag_long_bound {l : ℕ} {q D k k' A H z₀ z j j' Δ ε : ℝ}
    (hl : 100 ≤ l) (hq : 128 ≤ q) (hD : D = l / 2) (hDim : D = k + A)
    (hH : 0 ≤ H) (hHz : H + z₀ ≤ D) (hj : 0 ≤ j) (hjk : j ≤ k)
    (hjz : j ≤ z) (hr : z - j ≤ A - ε) (hz : z ≤ z₀) (hcut : z₀ - 2 * ε ≤ z)
    (hΔ : Δ ≤ H + z₀ + ε + (4 * Real.sqrt l + 1))
    (hsub : j' ≤ j) (hcodim : j - j' ≤ k - k') (hB : k' ≤ D - H / 2)
    (hν : k - k' ≤ 4 * flagSample l - 2) :
    z * (z₀ - z) + flagSupport k' j' z (D - H / 2) + (l - k) * (k - k') +
        flagIsotropic (2 * (A - z + j)) (A - z + j - ε) +
        4 * flagSample l * l + Real.logb q (flagPrefactor l q) ≤
      k * A + A ^ 2 / 2 + 3 * D * ε - max (Δ - 3 * ε) 0 / (2 * D) * A * min k A +
        48 / 5 * l * Real.sqrt l := by
  have hl' : (100 : ℝ) ≤ l := by exact_mod_cast hl
  have hd : 0 < D := by linarith only [hl', hD]
  have hsum := flag_exponent_bound (l : ℝ) hd hDim hH hHz hj hjk hjz hr hz hcut
    (ρ := 4 * Real.sqrt l + 1) (by positivity) hΔ hsub hcodim hB
  rw [hD] at hsum ⊢
  linarith only [hsum, flag_numeric_loss hl hq hν,
    mul_nonneg (Nat.cast_nonneg l) (Real.sqrt_nonneg l)]

/-- The exponents of the two Gaussian bounds suffice throughout the short branch. -/
theorem flag_short_bound {l k c Δ : ℝ} (hl : 0 < l) (hk : 0 ≤ k)
    (hkc : k ≤ c) (hc : c ≤ l / 2) (hΔ : Δ ≤ l - c) :
    let D := l / 2
    let A := D - k
    let ε := D - c
    k * (l - k) + c * (l - c) + 2 ≤
      k * A + A ^ 2 / 2 + 3 * D * ε - max (Δ - 3 * ε) 0 / (2 * D) * A * min k A +
        (l ^ 2 / 2 + 2) := by
  have hmain := flag_main_nonneg (D := l / 2) (Δ := Δ) (by positivity) hk
    (sub_nonneg.mpr (hkc.trans hc)) (sub_nonneg.mpr hc) (by linarith only [hΔ])
  dsimp only
  linarith only [hmain, sq_nonneg (l / 2 - k), sq_nonneg (l / 2 - c)]

end

end Thresholds
