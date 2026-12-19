import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Arithmetic for the random intersections in Section 2.
The component dimensions and conditional containment estimates are inputs. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds

/-- Over any extension L of the sampling field K, independent restriction columns
bound the fraction of coefficient vectors reaching a fixed affine target. -/
theorem cut_restriction_probability {ι K L V : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Fintype K] [Field L] [Algebra K L] [AddCommGroup V] [Module L V]
    {I : Finset ι} {A : Finset (ι → K)} {v : ι → V} {target : V}
    (hind : LinearIndependent L (fun i : I => v i))
    (hA : ∀ c ∈ A, ∑ i, algebraMap K L (c i) • v i = target) :
    (A.card : ℝ) / (Fintype.card K : ℝ) ^ Fintype.card ι ≤
      (Fintype.card K : ℝ) ^ (-(I.card : ℝ)) := by
  let f : A × (I → K) → (ι → K) :=
    fun x i => if hi : i ∈ I then x.2 ⟨i, hi⟩ else x.1.val i
  have hf : Function.Injective f := by
    rintro ⟨x, g⟩ ⟨y, h⟩ he
    have hrest (i : ι) (hi : i ∉ I) : x.val i = y.val i := by
      simpa [f, hi] using congrFun he i
    let r (i : ι) := algebraMap K L (x.val i) - algebraMap K L (y.val i)
    have hrow : ∑ i : I, r i • v i = 0 := by
      rw [Finset.sum_coe_sort I (fun i => r i • v i)]
      calc
        _ = ∑ i, r i • v i := by
          apply Finset.sum_subset (Finset.subset_univ I)
          intro i _ hi
          simp [r, hrest i hi]
        _ = 0 := by
          simp only [r, sub_smul, Finset.sum_sub_distrib, hA x.val x.property,
            hA y.val y.property, sub_self]
    have hz := Fintype.linearIndependent_iff.mp hind (fun i => r i) hrow
    apply Prod.ext
    · apply Subtype.ext
      funext i
      by_cases hi : i ∈ I
      · exact (algebraMap K L).injective (sub_eq_zero.mp (hz ⟨i, hi⟩))
      · exact hrest i hi
    · funext i
      simpa [f, i.property] using congrFun he i.val
  have hcard : A.card * Fintype.card K ^ I.card ≤ Fintype.card K ^ Fintype.card ι := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf
  have hq : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Real.rpow_neg hq.le, Real.rpow_natCast, ← one_div, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul]
  exact_mod_cast hcard

/-- Echelon pivot count for the tangent estimate. Each off-diagonal pivot belongs
to the row of one of its endpoints, so its multiplicity is at most two. -/
theorem tangent_pivot_count {ι : Type*} [DecidableEq ι] {I : Finset ι}
    {pivots : ι → Finset (ι × ι)} {u : ℕ}
    (hsize : ∀ i ∈ I, u - 1 ≤ (pivots i).card)
    (hend : ∀ i ∈ I, ∀ p ∈ pivots i, p.1 = i ∨ p.2 = i) :
    (u + 1) * I.card ≤ 2 * (I.card + (I.biUnion pivots).card) := by
  let U := I.biUnion pivots
  have hrow (i : ι) (hi : i ∈ I) : U.filter (· ∈ pivots i) = pivots i := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right,
      fun hp => ⟨Finset.mem_biUnion.mpr ⟨i, hi, hp⟩, hp⟩⟩
  have hcol (p : ι × ι) : (I.filter (fun i => p ∈ pivots i)).card ≤ 2 := by
    apply le_trans _ (Finset.card_le_two (a := p.1) (b := p.2))
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hi
    simpa [eq_comm] using hend i hi p hp
  have hsum : I.card * (u - 1) ≤ U.card * 2 := by
    calc
      _ = ∑ _i ∈ I, (u - 1) := by simp
      _ ≤ ∑ i ∈ I, (U.filter (· ∈ pivots i)).card := by
        apply Finset.sum_le_sum
        intro i hi
        rw [hrow i hi]
        exact hsize i hi
      _ = ∑ p ∈ U, (I.filter (fun i => p ∈ pivots i)).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
      _ ≤ ∑ _p ∈ U, 2 := Finset.sum_le_sum (fun p _ => hcol p)
      _ = U.card * 2 := by simp
  change (u + 1) * I.card ≤ 2 * (I.card + U.card)
  nlinarith [Nat.mul_le_mul_left I.card (show u ≤ u - 1 + 1 by omega)]

/-- The numerical bound on the Gaussian binomial product used to count j-spaces. -/
theorem cut_gaussian_bound {q : ℝ} {B j : ℕ} (hq : 5 ≤ q) (hj : j ≤ B) :
    (∏ i ∈ Finset.range j, (q ^ B - q ^ i)) / (∏ i ∈ Finset.range j, (q ^ j - q ^ i)) ≤
      4 * q ^ (j * (B - j)) := by
  have hq₁ : 1 ≤ q := by linarith
  have hq₀ : 0 < q := by linarith
  have hnum : (∏ i ∈ Finset.range j, (q ^ B - q ^ i)) ≤ (q ^ B) ^ j := by
    calc
      _ ≤ ∏ _i ∈ Finset.range j, q ^ B := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact sub_nonneg.mpr (pow_le_pow_right₀ hq₁ ((Finset.mem_range.mp hi).le.trans hj))
        · intro i _
          exact sub_le_self _ (by positivity)
      _ = _ := by simp
  have hprod (n : ℕ) (hn : n ≤ j) :
      1 - ∑ i ∈ Finset.range n, q ^ i / q ^ j ≤
        ∏ i ∈ Finset.range n, (1 - q ^ i / q ^ j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ht : 0 ≤ 1 - q ^ n / q ^ j := by
        apply sub_nonneg.mpr
        rw [div_le_iff₀ (by positivity), one_mul]
        exact pow_le_pow_right₀ hq₁ (by omega)
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega)) ht)
      have hnn : 0 ≤ (∑ i ∈ Finset.range n, q ^ i / q ^ j) * (q ^ n / q ^ j) := by positivity
      linarith
  have hsum : (∑ i ∈ Finset.range j, q ^ i / q ^ j) ≤ 1 / 4 := by
    rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hs : 0 ≤ ∑ i ∈ Finset.range j, q ^ i := by positivity
    nlinarith [geom_sum_mul q j]
  have hden : 1 / 4 * (q ^ j) ^ j ≤ ∏ i ∈ Finset.range j, (q ^ j - q ^ i) := by
    calc
      _ ≤ (∏ i ∈ Finset.range j, (1 - q ^ i / q ^ j)) * (q ^ j) ^ j :=
        mul_le_mul_of_nonneg_right (by linarith [hprod j le_rfl]) (by positivity)
      _ = (∏ i ∈ Finset.range j, (1 - q ^ i / q ^ j)) * ∏ _i ∈ Finset.range j, q ^ j := by
        simp
      _ = _ := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
  refine hnum.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hden (by positivity)))
  have he : B * j = j * (B - j) + j * j := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hj, Nat.mul_comm]
  rw [← pow_mul, he, pow_add, pow_mul q j j]
  exact le_of_eq (by ring)


/-- Cancel the multiplicity of the coordinatewise power maps against the degree bound. -/
theorem weighted_degree_ratio {B R w P M b : ℕ}
    (hM : M = B + R) (hb : b = M + w) (hP : P ≤ M) :
    ((10 : ℝ) ^ P * 12 ^ (M - P) * 6 ^ w) / (6 ^ B * 4 ^ R * 3 ^ w) =
      2 ^ b * (3 / 2) ^ R * (5 / 6) ^ P := by
  have hp : (10 : ℝ) ^ P * 12 ^ (M - P) = 12 ^ M * (5 / 6) ^ P := by
    calc
      _ = ((12 : ℝ) * (5 / 6)) ^ P * 12 ^ (M - P) := by norm_num
      _ = (12 ^ P * 12 ^ (M - P)) * (5 / 6) ^ P := by rw [mul_pow]; ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hP]
  have hy : (12 : ℝ) ^ B = 2 ^ B * 6 ^ B := by rw [← mul_pow]; norm_num
  have hz : (12 : ℝ) ^ R = 2 ^ R * (3 / 2) ^ R * 4 ^ R := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  have he : (6 : ℝ) ^ w = 2 ^ w * 3 ^ w := by rw [← mul_pow]; norm_num
  rw [hp, hb, hM, pow_add, pow_add, pow_add, hy, hz, he]
  apply (div_eq_iff (by positivity)).2
  ring

/-- The width conclusion given the lifted Bézout inequality, with terminal product D. -/
theorem weighted_degree_width {B R w P M b : ℕ} {L D : ℝ}
    (hM : M = B + R) (hb : b = M + w) (hP : P ≤ M)
    (hlift : L * (6 ^ B * 4 ^ R * 3 ^ w) ≤ 10 ^ P * 12 ^ (M - P) * 6 ^ w * D) :
    L ≤ 2 ^ b * (3 / 2) ^ R * (5 / 6) ^ P * D := by
  rw [← weighted_degree_ratio hM hb hP, div_mul_eq_mul_div]
  exact (le_div_iff₀ (by positivity)).2 hlift

/-- Tracing a chain in the restricted cone forces at least F containments. -/
theorem restricted_containments {B R P N j κ d c : ℕ}
    (hN : N = B + R - P) (hd : d ≤ min N (j + R))
    (hdrops : κ + (N - c) ≤ d) :
    κ + max 0 (B - P - j) ≤ c := by
  omega

/-- Natural subtraction encodes the positive part in F. -/
theorem containment_rank {S B P u j κ : ℕ}
    (hS : S ≤ B - P) (hu : u ≤ κ) (hj : u ≤ j) :
    S * u ≤ (B - P) * u ∧ (B - P) * u ≤ (κ + max 0 (B - P - j)) * j := by
  refine ⟨Nat.mul_le_mul_right u hS, ?_⟩
  calc
    _ ≤ (j + max 0 (B - P - j)) * u := Nat.mul_le_mul_right u (by omega)
    _ ≤ _ := by
      rw [add_mul, add_mul, mul_comm j u]
      exact Nat.add_le_add (Nat.mul_le_mul_right j hu) (Nat.mul_le_mul_left _ hj)

/-- The coefficient cost for summing over the two types of projections. -/
theorem cut_prefactor {B M : ℕ} (hB : B ≤ M) (hM : 2 ≤ M) :
    (1 + 4 * (B : ℝ)) * 2 ^ M ≤ 5 ^ (M ^ 2) := by
  have hlin (n : ℕ) : 1 + 4 * (n : ℝ) ≤ 5 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow : M + M ≤ M ^ 2 := by nlinarith
  calc
    _ ≤ (5 : ℝ) ^ M * 5 ^ M := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 5) M)
        (by positivity) (by positivity)
      exact (hlin B).trans (pow_le_pow_right₀ (by norm_num) hB)
    _ = 5 ^ (M + M) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hpow

/-- The exact real-power version of the leading-cone absorption estimate. -/
theorem cut_absorption {q : ℝ} {B M T : ℕ}
    (hq : 5 ≤ q) (hB : B ≤ M) (hM : 2 ≤ M) (hT : 2 * M ^ 2 ≤ T) :
    (1 + 4 * (B : ℝ)) * 2 ^ M * 3 ^ (M ^ 2) * q ^ ((B : ℝ) ^ 2 / 4) ≤
      q ^ (2 * M ^ 2) ∧ q ^ (2 * M ^ 2) ≤ q ^ T := by
  have hq₁ : 1 ≤ q := by linarith
  have hq₀ : 0 < q := by linarith
  have h3 : 3 ≤ q ^ ((3 : ℝ) / 4) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast hq₀.le, show (3 : ℝ) / 4 * ↑(4 : ℕ) = ↑(3 : ℕ) by norm_num,
      Real.rpow_natCast]
    exact (by norm_num : (3 : ℝ) ^ 4 ≤ 5 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hq 3)
  have hrest : 3 ^ (M ^ 2) * q ^ ((B : ℝ) ^ 2 / 4) ≤ q ^ (M ^ 2) := by
    calc
      _ ≤ (q ^ ((3 : ℝ) / 4)) ^ (M ^ 2) * q ^ ((B : ℝ) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h3 _) (by positivity)
      _ = q ^ ((3 : ℝ) / 4 * ↑(M ^ 2) + (B : ℝ) ^ 2 / 4) := by
        rw [Real.rpow_add hq₀, Real.rpow_mul_natCast hq₀.le]
      _ ≤ q ^ (↑(M ^ 2) : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hq₁
        push_cast
        have hBM : (B : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr
        linarith
      _ = _ := Real.rpow_natCast _ _
  refine ⟨?_, pow_le_pow_right₀ hq₁ hT⟩
  have hfirst := (cut_prefactor hB hM).trans (pow_le_pow_left₀ (by norm_num) hq _)
  rw [mul_assoc ((1 + 4 * (B : ℝ)) * 2 ^ M), two_mul (M ^ 2), pow_add]
  exact mul_le_mul hfirst hrest (by positivity) (by positivity)

/-- The lower inequality supplied by the ceiling in the choice of u. -/
theorem cut_ceiling_sq {S T u : ℕ} (hS : 0 < S)
    (hu : u = ⌈√(6 * (T : ℝ) / S)⌉₊) :
    6 * T ≤ S * u ^ 2 := by
  have hs : 0 < (S : ℝ) := by exact_mod_cast hS
  have hc : √(6 * (T : ℝ) / S) ≤ (u : ℝ) := by rw [hu]; exact Nat.le_ceil _
  have hsquare := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
  rw [Real.sq_sqrt (by positivity), div_le_iff₀ hs, mul_comm _ (S : ℝ)] at hsquare
  exact_mod_cast hsquare

/-- Both rank exponents dominate 3T. The cubic one even dominates 12T. -/
theorem cut_exponents {S T u : ℕ} (hS : 0 < S) (hT : S ^ 2 ≤ T)
    (hu : u = ⌈√(6 * (T : ℝ) / S)⌉₊) :
    36 * T ≤ u ^ 4 ∧ 12 * T ≤ 2 * u * (u + 2).choose 3 ∧
      6 * T ≤ S * u * (u + 1) := by
  have hs := cut_ceiling_sq hS hu
  have hfourth : 36 * T ≤ u ^ 4 := by
    apply Nat.le_of_mul_le_mul_left (c := S ^ 2) _ (by positivity)
    calc
      _ ≤ T * (36 * T) := Nat.mul_le_mul_right _ hT
      _ = (6 * T) ^ 2 := by ring
      _ ≤ (S * u ^ 2) ^ 2 := Nat.pow_le_pow_left hs 2
      _ = S ^ 2 * u ^ 4 := by ring
  refine ⟨hfourth, ?_, ?_⟩
  · have hc := Nat.descFactorial_eq_factorial_mul_choose (u + 2) 3
    norm_num [Nat.descFactorial, Nat.factorial] at hc
    have hbin : u ^ 3 ≤ 6 * (u + 2).choose 3 := by rw [← hc]; nlinarith
    nlinarith [Nat.mul_le_mul_left u hbin]
  · nlinarith [Nat.zero_le (S * u)]

/-- Exponent for a restricted y-projection, including the Gaussian subspace cost. -/
theorem restricted_cut_exponent {S B P u j κ : ℕ}
    (hS : S ≤ B - P) (hu : u ≤ κ) (hj : u ≤ j) :
    (j : ℝ) * ((B : ℝ) - j) -
      (↑(κ + max 0 (B - P - j)) : ℝ) * j * ((u : ℝ) + 1) / 2 ≤
      (B : ℝ) ^ 2 / 4 - (S : ℝ) * u * ((u : ℝ) + 1) / 2 := by
  obtain ⟨h₁, h₂⟩ := containment_rank hS hu hj
  have hrank : (S : ℝ) * u ≤ (↑(κ + max 0 (B - P - j)) : ℝ) * j := by
    exact_mod_cast h₁.trans h₂
  have hcost : (j : ℝ) * ((B : ℝ) - j) ≤ (B : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((B : ℝ) - 2 * j)]
  exact sub_le_sub hcost (by gcongr)

/-- Sum of the two majorants in the leading-cone estimate. -/
theorem leading_cut_union {q : ℝ} {S T u B M : ℕ}
    (hq : 5 ≤ q) (hS : 2 ≤ S) (hSB : S ≤ B) (hBM : B ≤ M) (hT : 2 * M ^ 2 ≤ T)
    (hu : u = ⌈√(6 * (T : ℝ) / S)⌉₊) :
    (2 : ℝ) ^ M * 3 ^ (M ^ 2) * q ^ (-(2 * (u : ℝ) * (u + 2).choose 3)) +
      4 * B * 2 ^ M * 3 ^ (M ^ 2) *
        q ^ ((B : ℝ) ^ 2 / 4 - (S : ℝ) * u * ((u : ℝ) + 1) / 2) ≤
      q ^ (-(2 * (T : ℝ))) := by
  have hq₁ : 1 ≤ q := by linarith
  have hq₀ : 0 < q := by linarith
  have hST : S ^ 2 ≤ T := (Nat.pow_le_pow_left (hSB.trans hBM) 2).trans (by omega)
  obtain ⟨_, hz, hy⟩ := cut_exponents (by omega : 0 < S) hST hu
  have hz' : 12 * (T : ℝ) ≤ 2 * (u : ℝ) * (u + 2).choose 3 := by exact_mod_cast hz
  have hy' : 6 * (T : ℝ) ≤ (S : ℝ) * u * ((u : ℝ) + 1) := by exact_mod_cast hy
  have hz'' : -(2 * (u : ℝ) * (u + 2).choose 3) ≤
      (B : ℝ) ^ 2 / 4 - 3 * (T : ℝ) := by
    linarith [sq_nonneg (B : ℝ), Nat.cast_nonneg (α := ℝ) T]
  have hy'' : (B : ℝ) ^ 2 / 4 - (S : ℝ) * u * ((u : ℝ) + 1) / 2 ≤
      (B : ℝ) ^ 2 / 4 - 3 * (T : ℝ) := by linarith
  obtain ⟨ha, ht⟩ := cut_absorption hq hBM (by omega) hT
  calc
    _ ≤ (2 : ℝ) ^ M * 3 ^ (M ^ 2) * q ^ ((B : ℝ) ^ 2 / 4 - 3 * (T : ℝ)) +
        4 * B * 2 ^ M * 3 ^ (M ^ 2) * q ^ ((B : ℝ) ^ 2 / 4 - 3 * (T : ℝ)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq₁ hz'') (by positivity))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq₁ hy'') (by positivity))
    _ = ((1 + 4 * (B : ℝ)) * 2 ^ M * 3 ^ (M ^ 2) * q ^ ((B : ℝ) ^ 2 / 4)) *
        q ^ (-(3 * (T : ℝ))) := by
      rw [sub_eq_add_neg, Real.rpow_add hq₀]
      ring
    _ ≤ q ^ T * q ^ (-(3 * (T : ℝ))) :=
      mul_le_mul_of_nonneg_right (ha.trans ht) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hq₀]
      ring_nf

private theorem cut_sum_bound {ι : Type*} {I : Finset ι} {p : ι → ℝ} {c C : ℝ}
    (hc : 0 ≤ c) (hcard : (I.card : ℝ) ≤ C) (hp : ∀ i ∈ I, p i ≤ c) :
    ∑ i ∈ I, p i ≤ C * c := by
  calc
    _ ≤ ∑ _i ∈ I, c := Finset.sum_le_sum hp
    _ = (I.card : ℝ) * c := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hc

/-- Cost of summing the conditional containment estimates over choices of step indices. -/
theorem cut_index_sum {ι : Type*} {I : Finset ι} {p : ι → ℝ} {M m : ℕ} {r q : ℝ}
    (hq : 0 < q) (hm : m ≤ M) (hI : I.card ≤ 2 ^ M)
    (hp : ∀ i ∈ I, p i ≤ (3 ^ M * q ^ (-r)) ^ m) :
    ∑ i ∈ I, p i ≤ 2 ^ M * 3 ^ (M ^ 2) * q ^ (-(r * m)) := by
  have hc : (I.card : ℝ) ≤ 2 ^ M := by exact_mod_cast hI
  refine (cut_sum_bound (by positivity) hc hp).trans ?_
  rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hq.le, neg_mul, ← mul_assoc]
  have hmm : M * m ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ hm
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hmm) (by positivity))
    (by positivity)

/-- Union over all admissible dimensions j. The inputs are the bound for the z case
and the bound for each y case after counting rational subspaces of dimension j. -/
theorem leading_cut_failure {q pz : ℝ} {py : ℕ → ℝ} {S T u B P M κ : ℕ}
    (hq : 5 ≤ q) (hS : 2 ≤ S) (hSB : S ≤ B - P) (hBM : B ≤ M) (hT : 2 * M ^ 2 ≤ T)
    (hu : u = ⌈√(6 * (T : ℝ) / S)⌉₊) (hκ : u ≤ κ)
    (hz : pz ≤ 2 ^ M * 3 ^ (M ^ 2) * q ^ (-(2 * (u : ℝ) * (u + 2).choose 3)))
    (hy : ∀ j ∈ Finset.Icc u B,
      py j ≤ 4 * 2 ^ M * 3 ^ (M ^ 2) * q ^ ((j : ℝ) * ((B : ℝ) - j) -
        (↑(κ + max 0 (B - P - j)) : ℝ) * j * ((u : ℝ) + 1) / 2)) :
    pz + ∑ j ∈ Finset.Icc u B, py j ≤ q ^ (-(2 * (T : ℝ))) := by
  have hq₁ : 1 ≤ q := by linarith
  have hq₀ : 0 < q := by linarith
  have hu₀ : 1 ≤ u := by
    have hs := cut_ceiling_sq (by omega : 0 < S) hu
    by_contra! h
    have hz' : u = 0 := by omega
    rw [hz'] at hs
    have hM : 2 ≤ M := by omega
    nlinarith
  have hcard : ((Finset.Icc u B).card : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast (show (Finset.Icc u B).card ≤ B by rw [Nat.card_Icc]; omega)
  refine le_trans ?_ (leading_cut_union hq hS (by omega : S ≤ B) hBM hT hu)
  refine add_le_add hz ?_
  rw [show 4 * (B : ℝ) * 2 ^ M * 3 ^ (M ^ 2) =
      B * (4 * 2 ^ M * 3 ^ (M ^ 2)) by ring, mul_assoc (B : ℝ)]
  apply cut_sum_bound (by positivity) hcard
  intro j hj
  apply (hy j hj).trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq₁
      (restricted_cut_exponent hSB hκ (Finset.mem_Icc.mp hj).1)) (by positivity)

/-- Fibre and height bounds force at least v+1 independent coordinates in the e projection. -/
theorem remaining_projection {M P N b w v κ j c f e : ℕ}
    (hP : P ≤ M) (hN : N = M - P) (hb : b = M + w) (hw : w = κ + v)
    (hκ : 0 < κ) (hj : j ≤ N)
    (hheight : b - P - j ≤ c) (hfibre : f ≤ N - j + κ - 1) (hproj : c ≤ f + e) :
    v + 1 ≤ e := by
  omega

/-- Adding the remaining N+w containment bounds gives the stated failure probability. -/
theorem cut_failure {M P N w b T : ℕ} {q p₀ D : ℝ} {p : ℕ → ℝ}
    (hq : 0 < q) (hD : 0 ≤ D) (hN : N = M - P) (hb : b = M + w)
    (h₀ : p₀ ≤ q ^ (-(2 * (T : ℝ))))
    (hp : ∀ i ∈ Finset.range (N + w), p i ≤ 4 ^ b * D * q ^ (-(T : ℝ))) :
    p₀ + ∑ i ∈ Finset.range (N + w), p i ≤
      q ^ (-(2 * (T : ℝ))) + b * 4 ^ b * D * q ^ (-(T : ℝ)) := by
  have hc : ((Finset.range (N + w)).card : ℝ) ≤ (b : ℝ) := by
    rw [Finset.card_range]
    exact_mod_cast (show N + w ≤ b by omega)
  refine add_le_add h₀ ?_
  rw [mul_assoc (b : ℝ), mul_assoc (b : ℝ)]
  exact cut_sum_bound (by positivity) hc hp

end Thresholds
