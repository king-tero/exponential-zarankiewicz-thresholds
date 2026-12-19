import Thresholds.FibreExp

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Flag

variable {l k c δ : ℕ} {q : ℝ}

/-- The fibre includes the full cost z(l − 2c) and an extra c − t in the
isotropic extension count. The latter costs at most l/2. -/
private theorem fibre_exponent_le (hl : 100 ≤ l) (hkc : k ≤ c) (hc : 2 * c ≤ l)
    {p : Params l} (hp : Valid p k c δ) :
    fibreExponent p k c ≤ mainExponent l k c δ + l * ((k : ℝ) - p.k'.val) +
      (4 * Real.sqrt l + 1) * (l / 2) / 8 + l / 2 := by
  let D := (l : ℝ) / 2
  let A := D - k
  let ε := D - c
  have hl' : (100 : ℝ) ≤ l := by exact_mod_cast hl
  have hD : 0 < D := by unfold D; linarith
  have hDim : D = (k : ℝ) + A := by unfold A; ring
  have hε : 0 ≤ ε := by
    have hc' : 2 * (c : ℝ) ≤ l := by exact_mod_cast hc
    unfold ε D
    linarith
  have hjk : (p.j.val : ℝ) ≤ k := by exact_mod_cast hp.hjk
  have hjz : (p.j.val : ℝ) ≤ p.z.val := by exact_mod_cast hp.hjz
  have hr : (p.z.val : ℝ) - p.j.val ≤ A - ε := by
    have h : ((p.z.val - p.j.val : ℕ) : ℝ) ≤ ((c - k : ℕ) : ℝ) := by
      exact_mod_cast (show p.z.val - p.j.val ≤ c - k by have := hp.hr; omega)
    rw [Nat.cast_sub hp.hjz, Nat.cast_sub hkc] at h
    unfold A ε
    linarith only [h]
  have hHz : (p.H.val : ℝ) + p.z.val ≤ D := by
    have h := hp.hH
    have hz := hp.hz
    unfold cap at hz
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact_mod_cast (show (p.H.val + p.z.val) * 2 ≤ l by omega)
  have hzD : (p.z.val : ℝ) ≤ D :=
    (le_add_of_nonneg_left (Nat.cast_nonneg p.H.val)).trans hHz
  have hcost : (p.z.val : ℝ) * ((l : ℝ) - 2 * c) ≤ 2 * D * ε := by
    rw [show (l : ℝ) - 2 * c = 2 * ε by unfold ε D; ring]
    linarith only [mul_le_mul_of_nonneg_right hzD hε]
  have hsub : (p.j'.val : ℝ) ≤ p.j.val := by exact_mod_cast hp.hsub
  have hcodim : (p.j.val : ℝ) - p.j'.val ≤ (k : ℝ) - p.k'.val := by
    have h : (p.j.val : ℝ) + p.k'.val ≤ k + (p.j'.val : ℝ) := by exact_mod_cast hp.hcodim
    linarith only [h]
  have hB : (p.k'.val : ℝ) ≤ D - p.H.val / 2 := by
    have h : 2 * (p.k'.val : ℝ) + p.H.val ≤ l := by exact_mod_cast hp.hB
    unfold D
    linarith only [h]
  have hsupport := flag_dimension_loss l (Nat.cast_nonneg _) hsub hjz hcodim hB
  have hiso := flag_isotropic_loss (D := D) (t := A - p.z.val + p.j.val) hε
    (by linarith only [hr]) (by linarith only [hDim, hjz, show (0 : ℝ) ≤ k by positivity])
  have hsave := flag_region_loss (ε := ε) (Δ := δ) (ρ := 4 * Real.sqrt l + 1)
    hD hDim (Nat.cast_nonneg _) (Nat.cast_nonneg _) hjk hjz
    (by linarith only [hr, hε]) hHz (by positivity) hp.hdelta
  have hid := flag_identity hDim p.H.val p.z.val p.j.val ε
  have hextra : (c : ℝ) - (k + (p.z.val : ℝ) - p.j.val) ≤ D := by
    unfold ε at hε
    linarith only [hε, hjz, show (0 : ℝ) ≤ k by positivity]
  dsimp only [fibreExponent, mainExponent, flagSupport, flagIsotropic, A, ε, D]
    at hcost hsupport hiso hsave hid hextra ⊢
  linarith only [hcost, hsupport, hiso, hsave, hid, hextra]

private theorem fibre_total_le (hl : 100 ≤ l) (hq : 128 ≤ q) (hkc : k ≤ c)
    (hc : 2 * c ≤ l) {p : Params l} (hp : Valid p k c δ) :
    fibreExponent p k c + 4 * flagSample l * l + Real.logb q (flagPrefactor l q) ≤
      mainExponent l k c δ + 181 / 20 * l * Real.sqrt l := by
  have hν : (k : ℝ) - p.k'.val ≤ 4 * flagSample l - 2 := by
    have h : (k : ℝ) + 2 ≤ p.k'.val + 4 * (compressionSize l : ℝ) := by exact_mod_cast hp.hν
    change (k : ℝ) + 2 ≤ p.k'.val + 4 * flagSample l at h
    linarith only [h]
  have hl' : (100 : ℝ) ≤ l := by exact_mod_cast hl
  have hs : 10 ≤ Real.sqrt l := Real.le_sqrt_of_sq_le (by linarith only [hl'])
  linarith only [fibre_exponent_le hl hkc hc hp, flag_numeric_loss hl hq hν,
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)]

private theorem prefactor_le (l : ℕ) (hq : 0 < q) :
    ((l : ℝ) + 1) ^ 5 * q ^ l * 32 ≤ flagPrefactor l q := by
  have h₁ : 1 ≤ (2 : ℝ) ^ (l : ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
  have h₂ : 1 ≤ (2 : ℝ) ^ ((l : ℝ) / 2 + 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have h : 32 ≤ (2 : ℝ) ^ (l : ℝ) * 4 ^ 4 * 2 ^ ((l : ℝ) / 2 + 2) := by
    linarith only [one_le_mul_of_one_le_of_one_le h₁ h₂]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((l : ℝ) + 1) ^ 5 * q ^ l)).trans_eq
  unfold flagPrefactor
  rw [Real.rpow_natCast, Real.rpow_natCast]
  ring

/-- Keeping the two strict compression losses gives a total error of
9.05 times l√l, including the extra factor for isotropic extensions. -/
theorem flag_budget_sharp (hl : 100 ≤ l) (hq : 128 ≤ q) (hkc : k ≤ c) (hc : 2 * c ≤ l)
    {p : Params l} (hp : Valid p k c δ) :
    ((l : ℝ) + 1) ^ 5 * ((q ^ (2 * compressionSize l * l)) ^ 2 * q ^ l) *
      (32 * q ^ fibreExponent p k c) ≤ q ^ (mainExponent l k c δ + 181 / 20 * l * Real.sqrt l) := by
  have hq₁ : 1 < q := by linarith only [hq]
  have hq₀ : 0 < q := zero_lt_one.trans hq₁
  have hcomp : (q ^ (2 * compressionSize l * l)) ^ 2 = q ^ (4 * flagSample l * l) := by
    rw [← pow_mul, ← Real.rpow_natCast]
    congr 1
    push_cast
    change 2 * flagSample l * l * 2 = _
    ring
  calc
    _ = (((l : ℝ) + 1) ^ 5 * q ^ l * 32) *
        (q ^ fibreExponent p k c * q ^ (4 * flagSample l * l)) := by rw [hcomp]; ring
    _ ≤ flagPrefactor l q * (q ^ fibreExponent p k c * q ^ (4 * flagSample l * l)) :=
      mul_le_mul_of_nonneg_right (prefactor_le l hq₀) (by positivity)
    _ = q ^ (fibreExponent p k c + 4 * flagSample l * l + Real.logb q (flagPrefactor l q)) := by
      rw [Real.rpow_add hq₀, Real.rpow_add hq₀, Real.rpow_logb hq₀ hq₁.ne'
        (by unfold flagPrefactor; positivity), mul_comm (flagPrefactor l q)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq₁.le (fibre_total_le hl hq hkc hc hp)

/-- Charge the five parameters, both compression records, the recorded
vector, the constant factor and the fibre to the long branch of Lemma 9. -/
theorem flag_budget (hl : 100 ≤ l) (hq : 128 ≤ q) (hkc : k ≤ c) (hc : 2 * c ≤ l)
    {p : Params l} (hp : Valid p k c δ) :
    ((l : ℝ) + 1) ^ 5 * ((q ^ (2 * compressionSize l * l)) ^ 2 * q ^ l) *
      (32 * q ^ fibreExponent p k c) ≤ q ^ (mainExponent l k c δ + circuitEta l) := by
  apply (flag_budget_sharp hl hq hkc hc hp).trans
  apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hq])
  have hl' : (100 : ℝ) ≤ l := by exact_mod_cast hl
  rw [circuitEta, ite_eq_right (not_lt.mpr hl')]
  linarith only [mul_nonneg (Nat.cast_nonneg l) (Real.sqrt_nonneg l)]

end Thresholds.Flag
