import Thresholds.Systems
import Thresholds.LeadCubic

/-! Tracing a large main-cone component with independent first-block coordinates. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo
open MvPolynomial Thresholds.Clean

variable {K : Type*} [Field K] {B R P N w : ℕ}

def zLarge (L : Type*) [Field L] [Algebra K L] (u : ℕ) (c : Fin P → Aux K B R w) :
    Set (Fin N → MainEq K B R w) :=
  {x | ∃ p ∈ (stage (cone L c) (mainForm L) x).minimalPrimes,
    2 * u ≤ dim p ∧ indepOn p Sum.inl u}

/-- Bound the number of choices of incidence times and the component factors
uniformly by the ambient dimension. -/
theorem trace_power {M N k : ℕ} {q r : ℝ} (hq : 0 ≤ q) (hN : N ≤ M) (hk : k ≤ N) :
    2 ^ N * (3 ^ M * q ^ (-r)) ^ k ≤ 2 ^ M * 3 ^ (M ^ 2) * q ^ (-((k : ℝ) * r)) := by
  rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hq, neg_mul, mul_comm r, ← mul_assoc]
  have hmk : M * k ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (hk.trans hN)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) hN)
      (pow_le_pow_right₀ (by norm_num) hmk) (by positivity) (by positivity))
    (Real.rpow_nonneg hq _)

/-- Uniform bound for the components of any prefix, also allowing extra
linear equations on the base coordinates. -/
theorem main_stage_components (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L]
    (c : Fin P → Aux K B R w) (S : Set (Poly L R B)) (hS : ∀ f ∈ S, f.totalDegree ≤ 1)
    (hN : P + N = B + R) (i : ℕ) (hi : i < N) (y : Fin i → MainEq K B R w) :
    ((stage (Ideal.span S ⊔ cone L c) (mainForm L) y).minimalPrimes.ncard : ℝ) ≤ 3 ^ (B + R) := by
  have haux (j : Fin P) : (auxForm L j (c j)).totalDegree ≤ 3 := by
    rw [auxForm, lead_map]
    exact (lead_degree (R := R) (w := w) (d := 5) _).trans (by decide)
  have hmain (j : ℕ) (_ : j < i) (a : MainEq K B R w) : (mainForm L j a).totalDegree ≤ 3 := by
    rw [mainForm, lead_map]
    exact lead_degree (R := R) (w := w) (d := 6) _
  have hb := stage_components (A := fun _ => MainEq K B R w) (g := mainForm L) (x := y)
    S hS (fun j : Fin P => auxForm L j (c j)) (fun _ => 3) (fun _ => by decide) haux
    (fun _ => 3) (fun _ _ => by decide) hmain
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add] at hb
  exact_mod_cast hb.trans (Nat.pow_le_pow_right (by decide : 0 < 3)
    (show P + i ≤ B + R by omega))

variable [Fintype K]

/-- A component with dimension at least 2u and u independent first-block
coordinates forces at least 2u cubic incidences along its ancestral chain. -/
theorem z_trace (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L]
    {u : ℕ} {c : Fin P → Aux K B R w} (hN : P + N = B + R) (hc : goodCone L N c) :
    Clean.prob (zLarge (N := N) L u c) ≤
      2 ^ (B + R) * 3 ^ ((B + R) ^ 2) *
        (Fintype.card K : ℝ) ^ (-(2 * (u : ℝ) * (u + 2).choose 3)) := by
  by_cases hk : 2 * u ≤ N
  · let : Finite (MainEq K B R w) := Module.finite_of_finite K
    let : Fintype (MainEq K B R w) := Fintype.ofFinite _
    have hb := trace_power (r := ((u + 2).choose 3 : ℝ))
      (q := (Fintype.card K : ℝ)) (by positivity) (show N ≤ B + R by omega) hk
    rw [Nat.cast_mul, Nat.cast_ofNat] at hb
    refine le_trans ?_ hb
    refine trace_many (A := fun _ => MainEq K B R w)
      (I := cone L c) (g := mainForm L) (n := N) (D := N) (k := 2 * u) (u := 2 * u)
      (fun p => indepOn p Sum.inl u) (fun _ p => indepOn p Sum.inl u)
      hc (by omega) (by positivity) (by positivity) ?_ ?_ ?_
    · intro i hi y
      simpa only [Ideal.span_empty, bot_sup_eq] using
        main_stage_components L c ∅ (by simp) hN i hi y
    · intro i _ y p _ hi
      exact cubic_bound K w hi
    · intro p _ hp i _ y q _ hqp
      exact indepOn_mono hqp hp
  · have he : zLarge (N := N) L u c = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨p, hp, hd, _⟩
      have : p.IsPrime := hp.1.1
      have hle : cone L c ≤ p := le_sup_left.trans hp.1.2
      obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hle
      apply hk
      refine hd.trans (le_trans ?_ (hc q hq))
      rcases hqp.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (dim_strict hq.1.1 hp.1.1 hlt).le
    rw [he, Clean.prob, Set.ncard_empty, Nat.cast_zero, zero_div]
    positivity

end Thresholds.Geo
