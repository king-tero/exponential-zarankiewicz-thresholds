import Thresholds
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Field

/-! Guard the dependencies of the public results and exercise the interval checker. -/

set_option autoImplicit false
set_option warningAsError true

/-- info: 'Thresholds.terminal_vandermonde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.terminal_vandermonde

/-- info: 'Thresholds.terminalDegree_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.terminalDegree_spec

/-- info: 'Thresholds.terminal_product_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.terminal_product_bound

/-- info: 'Thresholds.terminal_log_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.terminal_log_sum

/-- info: 'Thresholds.cut_restriction_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.cut_restriction_probability

/-- info: 'Thresholds.tangent_pivot_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.tangent_pivot_count

/-- info: 'Thresholds.weighted_degree_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.weighted_degree_ratio

/-- info: 'Thresholds.containment_rank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.containment_rank

/-- info: 'Thresholds.cut_absorption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.cut_absorption

/-- info: 'Thresholds.leading_cut_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.leading_cut_failure

/-- info: 'Thresholds.cut_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.cut_failure

/-- info: 'Thresholds.sided_width_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.sided_width_bound

/-- info: 'Thresholds.graphScaleBase_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.graphScaleBase_digits

/-- info: 'Thresholds.ordinary_width_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.ordinary_width_bound

/-- info: 'Thresholds.ordinary_width_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.ordinary_width_lower

/-- info: 'Thresholds.ordinary_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.ordinary_overlap

/-- info: 'Thresholds.ordinary_divisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.ordinary_divisible

/-- info: 'Thresholds.construction_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.construction_sizes

/-- info: 'Thresholds.construction_count_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.construction_count_bound

/-- info: 'Thresholds.construction_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.construction_union

/-- info: 'Thresholds.fallback_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.fallback_union

/-- info: 'Thresholds.small_field_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.small_field_union

/-- info: 'Thresholds.sided_crossover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.sided_crossover

/-- info: 'Thresholds.sided_before_crossover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.sided_before_crossover

/-- info: 'Thresholds.ordinary_crossover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.ordinary_crossover

/-- info: 'Thresholds.ordinary_before_crossover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.ordinary_before_crossover

/-- info: 'Thresholds.balanced_below_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.balanced_below_factorial

/-- info: 'Thresholds.balanced_below_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.balanced_below_three

/-- info: 'Thresholds.ordinary_below_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.ordinary_below_factorial

/-- info: 'Thresholds.ordinary_below_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.ordinary_below_nine

/-- info: 'Thresholds.ramsey_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.ramsey_eta

/-- info: 'Thresholds.compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.compression

/-- info: 'Thresholds.compression_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.compression_algebra

/-- info: 'Thresholds.flag_saving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.flag_saving

/-- info: 'Thresholds.flag_dimension_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.flag_dimension_loss

/-- info: 'Thresholds.flag_numeric_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.flag_numeric_loss

/-- info: 'Thresholds.flag_long_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.flag_long_bound

/-- info: 'Thresholds.flag_short_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.flag_short_bound

/-- info: 'Thresholds.circuit_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.circuit_identity

/-- info: 'Thresholds.circuit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.circuit_bound

/-- info: 'Thresholds.uniform_length_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.uniform_length_bound

/-- info: 'Thresholds.uniform_length_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.uniform_length_decay

/-- info: 'Thresholds.count_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.count_uniform

/-- info: 'Thresholds.symmetric_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.symmetric_independent

/-- info: 'Thresholds.symmetric_polynomial_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.symmetric_polynomial_uniform

/-- info: 'Thresholds.symmetric_event_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.symmetric_event_count

/-- info: 'Thresholds.geometric_iff_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.geometric_iff_minimal

/-- info: 'Thresholds.local_product_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.local_product_barrier

/-- info: 'Thresholds.Examples.concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Examples.concrete

/-- info: 'Thresholds.Flag.flag_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Flag.flag_long

/-- info: 'Thresholds.Flag.flag_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Flag.flag_count

/-- info: 'Thresholds.Flag.support_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Flag.support_record

/-- info: 'Thresholds.Flag.flat_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Flag.flat_count

/-- info: 'Thresholds.Flag.iso_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Flag.iso_count

/-- info: 'Thresholds.Flag.flag_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Flag.flag_record

/-- info: 'Thresholds.Flag.fibre_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Flag.fibre_count

/-- info: 'Thresholds.Flag.flag_budget_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Flag.flag_budget_sharp

/-- info: 'Thresholds.Quad.quadratic_rank_of_krullDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Quad.quadratic_rank_of_krullDim

/-- info: 'Thresholds.Quad.quadratic_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Quad.quadratic_rank

/-- info: 'Thresholds.Quad.component_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Quad.component_coords

/-- info: 'Thresholds.Quad.transport_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Quad.transport_component

/-- info: 'Thresholds.Quad.coordinate_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Quad.coordinate_jump

/-- info: 'Thresholds.Quad.jet_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Quad.jet_rank

/-- info: 'Thresholds.Clean.clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Clean.clean

/-- info: 'Thresholds.Clean.clean_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Clean.clean_short

/-- info: 'Thresholds.Clean.clean_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Clean.clean_success

/-- info: 'Thresholds.Clean.clean_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Clean.clean_decay

/-- info: 'Thresholds.Clean.formal_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Clean.formal_draw

/-- info: 'Thresholds.Clean.independent_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Clean.independent_vertices

/-- info: 'Thresholds.Clean.vertex_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Clean.vertex_moments

/-- info: 'Thresholds.Clean.expected_circuits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Clean.expected_circuits

/-- info: 'Thresholds.Clean.stratum_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Clean.stratum_count

/-- info: 'Thresholds.Clean.delete_circuits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Clean.delete_circuits

/-- info: 'Thresholds.Clean.circuit_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Clean.circuit_flag

/-- info: 'Thresholds.Clean.push_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Clean.push_prob

/-- info: 'Thresholds.Clean.poly_spaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Clean.poly_spaces

/-- info: 'Thresholds.Clean.poly_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Clean.poly_le

/-- info: 'Thresholds.Clean.prob_locus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Clean.prob_locus

open Thresholds Thresholds.Crossover

example : ordinaryWidth 4656 < 9 ^ 4656 :=
  (ordinary_below_nine (by decide)).mpr (by decide)

example : ¬ ordinaryWidth 4657 < 9 ^ 4657 := by
  rw [ordinary_below_nine (by decide)]
  decide

example : ¬ ordinaryWidth 4658 < 9 ^ 4658 := by
  rw [ordinary_below_nine (by decide)]
  decide

example : ordinaryWidth 4659 < 9 ^ 4659 :=
  (ordinary_below_nine (by decide)).mpr (by decide)

-- Wrong direction, missing endpoint, wrong root and wrong degree.
example : validSpan true 9 true 4649 4656 ordinaryPowerGap = false := by decide +kernel
example : validSpan false 0 true 51 4901 sidedFactorialAbove = false := by decide +kernel
example : validSpan false 0 false 2 17 [⟨17, 4, 4, [(1, 7), (9, 4)]⟩] = false := by decide +kernel
example : validSpan false 0 false 2 17 [⟨17, 5, 4, [(1, 6), (9, 4)]⟩] = false := by decide +kernel

namespace Verification
open MvPolynomial Thresholds.Quad

/-- A coordinate can occur in any number of positions. For example, duplicating
each coordinate gives a diagonal subspace with no standard axis points. -/
theorem repeated_coordinates (K : Type*) [Field K] [Infinite K]
    {σ ρ : Type*} [Fintype σ] [Fintype ρ] (f : ρ → σ) (hf : Function.Surjective f) :
    Fintype.card σ * (Fintype.card σ + 1) ≤
      2 * Set.finrank K (Set.range (mon (Set.range (fun x : σ → K => x ∘ f)))) := by
  let V : Set (ρ → K) := Set.range (fun x : σ → K => x ∘ f)
  let φ := (MvPolynomial.rename (R := K) f).toRingHom
  have hker : vanishingIdeal K V = RingHom.ker φ := by
    ext p
    rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
    change (∀ x ∈ V, aeval x p = 0) ↔ rename f p = 0
    constructor
    · intro h
      apply MvPolynomial.funext
      intro x
      rw [eval_rename, map_zero]
      simpa only [aeval_eq_eval] using h _ (Set.mem_range_self x)
    · rintro h _ ⟨x, rfl⟩
      rw [← aeval_rename, h, map_zero]
  have hsurj : Function.Surjective φ := MvPolynomial.rename_surjective f hf
  have hdim : Set.finrank K V = Fintype.card σ := by
    let e := LinearMap.funLeft K K f
    have hi : Function.Injective e := by
      intro x y hxy
      funext i
      obtain ⟨j, rfl⟩ := hf i
      exact congrFun hxy j
    change Module.finrank K (Submodule.span K (LinearMap.range e : Set (ρ → K))) = _
    rw [Submodule.span_eq, LinearMap.finrank_range_of_inj hi, Module.finrank_pi]
  rw [← hdim]
  apply quadratic_rank_of_krullDim
  intro x hx
  refine ⟨V, Set.Subset.rfl, hx, ?_, ?_⟩
  · rw [hker]
    exact RingHom.ker_isPrime φ
  · rw [hdim, hker, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)]
    simpa [Nat.card_eq_fintype_card] using
      ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := K) σ

local instance : Fact (Nat.Prime 65537) := ⟨by norm_num⟩

/-- A nontrivial lower bound over a specific field for many simultaneous parameters. -/
theorem positive_probability {S d : ℕ} (hd : 2 ≤ d) (hl : 32 ≤ S) (hu : S ≤ 32768) :
    55 / 64 < Clean.prob (Clean.good (ZMod 65537) d S S) := by
  have hq : 2 * S < Fintype.card (ZMod 65537) := by rw [ZMod.card]; omega
  apply lt_of_lt_of_le _ (Clean.clean_success (ZMod 65537) hd hl le_rfl hq).1
  rw [ZMod.card, Nat.cast_ofNat]
  have hr : 256 < Real.sqrt 65537 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hb : (36 : ℝ) / Real.sqrt 65537 < 9 / 64 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 65537)]
    linarith
  linarith

end Verification

/-- info: 'Verification.repeated_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.repeated_coordinates

/-- info: 'Verification.positive_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.positive_probability
noncomputable section
namespace Verification
open Thresholds.Geo Thresholds.Clean Thresholds.Bezout MvPolynomial

abbrev SharpField := AlgebraicClosure (ZMod 2)
abbrev SharpIndex := Fin 1 ⊕ Fin 1

/-- In coordinates `(z, y)`, the two cuts are `yz - 1` and `y² + z³`. -/
def sharpSystem : SharpIndex → Poly SharpField 1 1 :=
  let z : Poly SharpField 1 1 := X (.inl 0)
  let y : Poly SharpField 1 1 := X (.inr 0)
  Sum.elim (fun _ => y * z - 1) (fun _ => y ^ 2 + z ^ 3)

private theorem sharp_spaces (i : SharpIndex) :
    sharpSystem i ∈ cutSpaces SharpField 1 1 1 1 0 1 i := by
  have hz : X (.inl 0) ∈ firstAffine SharpField 1 1 :=
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have hy : X (.inr 0) ∈ allAffine SharpField 1 1 :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨0, rfl⟩)
  rcases i with i | i
  · have h1 : 1 ∈ firstAffine SharpField 1 1 :=
      Submodule.subset_span (Set.mem_insert _ _)
    have h1' : 1 ∈ allAffine SharpField 1 1 := Submodule.mem_sup_left h1
    apply (polyC SharpField 1 1).sub_mem
    · rw [mul_comm]
      exact Submodule.mul_mem_mul hz hy
    · simpa only [one_mul, polyC] using Submodule.mul_mem_mul h1 h1'
  · apply afterFirst_le SharpField 1 1 1 (Fin.natAdd 1 : Fin 0 → Fin 1) i
    apply Submodule.mem_sup_left
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.pow_mem_pow _ hy 2))
      (Submodule.mem_sup_right (Submodule.pow_mem_pow _ hz 3))

private theorem sharp_roots :
    Set.Finite {z : SharpField | z ^ 5 = 1} ∧ {z : SharpField | z ^ 5 = 1}.ncard = 5 := by
  classical
  have hsep := Polynomial.separable_X_pow_sub_C' 2 5 (1 : SharpField) (by decide) one_ne_zero
  have he : {z : SharpField | z ^ 5 = 1} =
      ((Polynomial.X ^ 5 - Polynomial.C (1 : SharpField)).roots.toFinset : Set SharpField) := by
    ext z
    rw [Finset.mem_coe, Multiset.mem_toFinset, Set.mem_ofPred_eq]
    exact (Polynomial.mem_nthRoots (by decide : 0 < 5)).symm
  rw [he, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_C]
  exact ⟨Finset.finite_toSet _, rfl⟩

private theorem sharp_equations (x : SharpIndex → SharpField) :
    x ∈ zeros sharpSystem ↔
      x (.inr 0) * x (.inl 0) = 1 ∧ x (.inr 0) ^ 2 = x (.inl 0) ^ 3 := by
  constructor
  · intro h
    simpa only [sharpSystem, Sum.elim_inl, Sum.elim_inr, map_mul, map_sub, map_one,
      map_add, map_pow, eval_X, sub_eq_zero, CharTwo.add_eq_zero] using
      And.intro (h (.inl 0)) (h (.inr 0))
  · rintro ⟨h₁, h₂⟩ (i | i) <;>
      simp [sharpSystem, h₁, h₂, CharTwo.add_self_eq_zero]

private def sharpPoint (z : SharpField) : SharpIndex → SharpField :=
  Sum.elim (fun _ => z) (fun _ => z⁻¹)

private theorem sharp_points :
    zeros sharpSystem = sharpPoint '' {z : SharpField | z ^ 5 = 1} := by
  ext x
  rw [sharp_equations]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨x (.inl 0), ?_, ?_⟩
    · change x (.inl 0) ^ 5 = 1
      rw [show 5 = 3 + 2 by decide, pow_add, ← h₂, ← mul_pow, h₁, one_pow]
    · funext i
      rcases i with i | i
      · rw [Fin.eq_zero i]
        rfl
      · rw [Fin.eq_zero i]
        exact (eq_inv_of_mul_eq_one_left h₁).symm
  · rintro ⟨z, hz, rfl⟩
    change z ^ 5 = 1 at hz
    have h0 : z ≠ 0 := by
      intro h
      simp [h] at hz
    have h : z ^ 2 * z ^ 3 = 1 := (pow_add z 2 3).symm.trans hz
    exact ⟨inv_mul_cancel₀ h0, (inv_pow z 2).trans (inv_eq_of_mul_eq_one_right h)⟩

/-- The deterministic weighted bound is attained in characteristic two with
`B = R = P = N = 1`, `w = 0`, and `T = 1`. -/
theorem sharp_width :
    (∀ i, sharpSystem i ∈ cutSpaces SharpField 1 1 1 1 0 1 i) ∧
    (zeros sharpSystem).Finite ∧ (zeros sharpSystem).ncard = 5 ∧
    ((zeros sharpSystem).ncard : ℝ) = 4 * (3 / 2) * (5 / 6) := by
  have hi : Function.Injective sharpPoint := fun _ _ h => congrFun h (.inl 0)
  have hf : (zeros sharpSystem).Finite := sharp_points.symm ▸ sharp_roots.1.image sharpPoint
  have hc : (zeros sharpSystem).ncard = 5 := by
    rw [sharp_points, Set.ncard_image_of_injective _ hi, sharp_roots.2]
  refine ⟨sharp_spaces, hf, hc, le_antisymm ?_ ?_⟩
  · have h := cut_width (B := 1) (R := 1) (P := 1) (N := 1) (w := 0) (T := 1)
      (RingHom.id SharpField) sharpSystem sharp_spaces rfl
      (by simpa only [MvPolynomial.map_id] using hf)
    rw [Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.prod_empty] at h
    simpa only [MvPolynomial.map_id, pow_one, mul_one, show (2 : ℝ) ^ (1 + 1 + 0 : ℕ) = 4 by
      norm_num] using h
  · rw [hc]
    norm_num

end Verification
end

/-- info: 'Thresholds.Bezout.rank_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Bezout.rank_step

/-- info: 'Thresholds.Bezout.min_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Bezout.min_coords

/-- info: 'Thresholds.Bezout.mass_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Bezout.mass_erase

/-- info: 'Thresholds.Bezout.mass_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Bezout.mass_cut

/-- info: 'Thresholds.Bezout.mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Bezout.mass_bound

/-- info: 'Thresholds.Bezout.affine_bezout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Bezout.affine_bezout

/-- info: 'Thresholds.Bezout.bezout_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Bezout.bezout_components

/-- info: 'Thresholds.Bezout.bezout_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Bezout.bezout_points

/-- info: 'Thresholds.Bezout.weighted_bezout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Bezout.weighted_bezout

/-- info: 'Thresholds.Bezout.ncard_minimal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Bezout.ncard_minimal_eq

/-- info: 'Thresholds.Bezout.choose_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Bezout.choose_lift

/-- info: 'Thresholds.Geo.cut_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.cut_width

/-- info: 'Thresholds.Geo.extra_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.extra_slices

/-- info: 'Thresholds.Geo.independent_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.independent_block

/-- info: 'Thresholds.Geo.dim_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.dim_strict

/-- info: 'Thresholds.Geo.stage_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.stage_components

/-- info: 'Thresholds.Geo.chain_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.chain_bound

/-- info: 'Thresholds.Geo.hits_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.hits_choose

/-- info: 'Thresholds.Geo.incident_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.incident_sum

/-- info: 'Thresholds.Geo.trace_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.trace_many

/-- info: 'Thresholds.Geo.finite_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.finite_failure

/-- info: 'Verification.sharp_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.sharp_width

noncomputable section
namespace Verification

open Thresholds Thresholds.Clean Thresholds.Geo

local notation "GF" => GaloisField 2 16
local instance : Fintype GF := Fintype.ofFinite _

private theorem field_parameters : extra 2 8 0 = 9 ∧ degreeProduct 8 9 = 458752 := by
  have hu : scaleU 2 8 = 5 := by
    change scaleU 2 (crossoverT false 2) = 5
    have h := @Crossover.u_le_iff false 2
    apply le_antisymm ((h (u := 5) (by decide)).mpr (by decide))
    by_contra! h'
    exact (by decide : ¬ 6 * (if false then 12 else 2) * 2 ≤ 4^2)
      ((h (u := 4) (by decide)).mp (by omega))
  have hv : scaleV 8 = 4 := by
    apply le_antisymm (scaleV_le_iff.mpr (by decide))
    by_contra! h
    exact (by decide : ¬ 24 * 8 ≤ 3^4) (scaleV_le_iff.mp (show scaleV 8 ≤ 3 by omega))
  constructor
  · simp [extra, hu, hv]
  · unfold degreeProduct
    rw [block_product_eq 8 9 [(1,7),(9,4)] (by decide +kernel)]
    decide +kernel

/-- Characteristic two with all random-intersection hypotheses, including
the full terminal block. There are no auxiliary equations. -/
theorem field_failure (c : Fin 0 → Aux GF 2 0 9) :
    prob {z : Draw GF 2 0 2 9 8 |
      939524096 < (solutions c z.1 z.2).ncard} < (1:ℝ) / 10^24 := by
  have hq : Fintype.card GF = 65536 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 16 (by decide)]
    decide
  obtain ⟨hw, hd⟩ := field_parameters
  have hc : goodCone (AlgebraicClosure GF) 2 c := by
    intro p _
    simpa [Block, Fintype.card_sum] using dim_le p
  have h := excess_probability (AlgebraicClosure GF) (by rw [hq]; decide)
    (by decide) hc (by decide : 2 ≤ (2:ℕ)) (by decide) (by decide : 2*(2+0)^2 ≤ (8:ℕ)) hw.symm
  apply lt_of_le_of_lt _ (lt_of_le_of_lt h ?_)
  · apply prob_mono
    intro z hz
    change 939524096 < (solutions c z.1 z.2).ncard at hz
    change width 2 0 0 9 8 < ((solutions c z.1 z.2).ncard : ℝ)
    rw [show width 2 0 0 9 8 = 939524096 by norm_num [width, hd]]
    exact_mod_cast hz
  · unfold Geo.failure
    rw [hq, hd]
    norm_num [Real.rpow_neg, Real.rpow_ofNat]

end Verification
end
/-- info: 'Thresholds.Geo.filtered_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.filtered_base

/-- info: 'Thresholds.Geo.filtered_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.filtered_step

/-- info: 'Thresholds.Geo.filtered_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.filtered_finite

/-- info: 'Thresholds.Geo.fibre_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.fibre_projection

/-- info: 'Thresholds.Geo.initial_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.initial_dim

/-- info: 'Thresholds.Geo.prefix_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.prefix_indep

/-- info: 'Thresholds.Geo.ann_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.ann_rank

/-- info: 'Thresholds.Geo.orbit_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.orbit_coords

/-- info: 'Thresholds.Geo.bilinear_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.bilinear_bound

/-- info: 'Thresholds.Geo.cubic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.cubic_bound

/-- info: 'Thresholds.Geo.quadratic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.quadratic_bound

/-- info: 'Thresholds.Geo.subspace_count_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.subspace_count_two

/-- info: 'Thresholds.Geo.z_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.z_trace

/-- info: 'Thresholds.Geo.y_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.y_trace

/-- info: 'Thresholds.Geo.leading_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.leading_failure

/-- info: 'Thresholds.Geo.main_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.main_bound

/-- info: 'Thresholds.Geo.term_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.term_bound

/-- info: 'Thresholds.Geo.main_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.main_failure

/-- info: 'Thresholds.Geo.term_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.term_failure

/-- info: 'Thresholds.Geo.aux_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.aux_failure

/-- info: 'Thresholds.Geo.random_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.random_intersection

/-- info: 'Thresholds.Geo.solutions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.solutions_le

/-- info: 'Thresholds.Geo.locus_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.locus_width

/-- info: 'Thresholds.Geo.intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.intersection

/-- info: 'Thresholds.Geo.excess_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Geo.excess_probability

/-- info: 'Thresholds.Quad.quadratic_rank_of_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Quad.quadratic_rank_of_coords

/-- info: 'Verification.field_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.field_failure

/-- info: 'PNT.WeakPNT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PNT.WeakPNT

/-- info: 'PNT.chebyshev_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PNT.chebyshev_asymptotic

/-- info: 'Thresholds.prime_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.prime_near

/-- info: 'Thresholds.prime_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.prime_above

/-- info: 'Thresholds.Sided.select_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.select_matrix

/-- info: 'Thresholds.Sided.few_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.few_columns

/-- info: 'Thresholds.Sided.bad_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.bad_bound

/-- info: 'Thresholds.Sided.pattern_cost_forty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.pattern_cost_forty

/-- info: 'Thresholds.Sided.pattern_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.pattern_union

/-- info: 'Thresholds.Sided.sided_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.sided_array

/-- info: 'Thresholds.Sided.sided_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.sided_finite

/-- info: 'Thresholds.Sided.arity_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.arity_bound

/-- info: 'Thresholds.Sided.transfer_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.transfer_density

/-- info: 'Thresholds.Sided.sided_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.sided_product

/-- info: 'Thresholds.Sided.sided_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.sided_uniform


namespace Verification

open Thresholds Thresholds.Sided Thresholds.Colour

/-- Swapping the forbidden dimensions changes the maximum even on two entries. -/
theorem sided_orientation : z 2 1 1 2 = 2 ∧ z 2 1 2 1 = 1 := by
  constructor
  · have h := z_upper 2 1 (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
    norm_num at h
    apply Nat.le_antisymm (by exact_mod_cast h)
    let A : Fin 2 → Fin 1 → Prop := fun _ _ => True
    have hf : avoids A 1 2 := by
      intro _ c
      have hc := Fintype.card_le_of_injective _ c.injective
      simp at hc
    simpa [ones, A] using le_z hf
  · have h := z_upper 2 1 (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
    norm_num [Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0)] at h
    apply Nat.le_antisymm (by exact_mod_cast h)
    let A : Fin 2 → Fin 1 → Prop := fun i _ => i = 0
    have hf : avoids A 2 1 := by
      intro r c he
      exact (by decide : (0:Fin 2) ≠ 1) (r.injective ((he 0 0).trans (he 1 0).symm))
    simpa [ones, A, Fin.sum_univ_two] using le_z hf

/-- On two vertices the single edge is allowed for K_{1,2} but forbidden for K_{1,1}. -/
theorem ordinary_edges :
    SimpleGraph.extremalNumber 2 (completeBipartiteGraph (Fin 1) (Fin 2)) = 1 ∧
    SimpleGraph.extremalNumber 2 (completeBipartiteGraph (Fin 1) (Fin 1)) = 0 := by
  have hp : possible (Fin 1) 2 1 1 2 := by
    refine ⟨fun _ => 0, ?_⟩
    intro E _ hc _ γ
    refine (Set.ncard_le_ncard (t := (↑(E 0) : Set (Fin 2))ᶜ)
      (fun x hx => hx.2.1 0)).trans ?_
    rw [Set.ncard_compl, Nat.card_fin, Set.ncard_coe_finset, hc]
  have hlo := possible_extremalNumber (t := 2) hp (by decide) (by decide)
  have h₁ := kst_graph 2 2 (by decide : 1 ≤ 1)
  have h₀ := kst_graph 2 1 (by decide : 1 ≤ 1)
  norm_num at h₁ h₀
  have hz : 2 * SimpleGraph.extremalNumber 2 (completeBipartiteGraph (Fin 1) (Fin 1)) ≤ 0 := by
    exact_mod_cast h₀
  omega

end Verification


/-- info: 'Thresholds.eventual_sided_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.eventual_sided_base

/-- info: 'Thresholds.eventual_4571' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.eventual_4571

/-- info: 'Thresholds.Sided.kst_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.kst_count

/-- info: 'Thresholds.Sided.kst_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.kst_mean

/-- info: 'Thresholds.Sided.kst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.kst

/-- info: 'Thresholds.Sided.z_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.z_attained

/-- info: 'Thresholds.Sided.z_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.z_upper

/-- info: 'Thresholds.Sided.zarankiewicz_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.zarankiewicz_uniform

/-- info: 'Thresholds.Colour.fits_possible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.fits_possible

/-- info: 'Thresholds.Colour.possible_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.possible_mono

/-- info: 'Thresholds.Colour.possible_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.possible_change

/-- info: 'Thresholds.Colour.specialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.specialize

/-- info: 'Thresholds.Colour.ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.ambient

/-- info: 'Thresholds.Colour.nice_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.nice_failure

/-- info: 'Thresholds.Colour.main_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.main_failure

/-- info: 'Thresholds.Colour.conditional_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.conditional_failure

/-- info: 'Thresholds.Colour.main_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.main_probability

/-- info: 'Thresholds.Colour.vertex_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.vertex_errors

/-- info: 'Thresholds.Colour.main_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.main_vertices

/-- info: 'Thresholds.Colour.main_possible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.main_possible

/-- info: 'Thresholds.Colour.full_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.full_strong

/-- info: 'Thresholds.Colour.full_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.full_failure

/-- info: 'Thresholds.Colour.fallback_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.fallback_probability

/-- info: 'Thresholds.Colour.fallback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.fallback

/-- info: 'Thresholds.Colour.random_of_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.random_of_count

/-- info: 'Thresholds.Colour.random_small_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.random_small_finite

/-- info: 'Thresholds.Colour.random_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.random_small

/-- info: 'Thresholds.Colour.level_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.level_two

/-- info: 'Thresholds.Colour.level_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.level_lower

/-- info: 'Thresholds.Colour.level_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.level_upper

/-- info: 'Thresholds.Colour.colouring_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.colouring_uniform

/-- info: 'Thresholds.Colour.simultaneous_colouring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.simultaneous_colouring

/-- info: 'Thresholds.Colour.large_enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.large_enough

/-- info: 'Thresholds.Colour.graph_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.graph_density

/-- info: 'Thresholds.Colour.exact_colouring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.exact_colouring

/-- info: 'Thresholds.Colour.free_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.free_iff

/-- info: 'Thresholds.Colour.possible_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.possible_graph

/-- info: 'Thresholds.Colour.possible_extremalNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.possible_extremalNumber

/-- info: 'Thresholds.Colour.ordinary_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.ordinary_product

/-- info: 'Thresholds.Colour.ordinary_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.ordinary_uniform

/-- info: 'Thresholds.Colour.ordinary_4571' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.ordinary_4571

/-- info: 'Thresholds.Colour.kst_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.kst_graph

/-- info: 'Thresholds.Colour.kst_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.kst_upper

/-- info: 'Thresholds.Colour.ordinary_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.ordinary_sharp

/-- info: 'Verification.sided_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.sided_orientation

/-- info: 'Verification.ordinary_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.ordinary_edges

/-- info: 'Thresholds.Colour.fits_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.fits_embedding

/-- info: 'Thresholds.App.avoid_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.avoid_group

/-- info: 'Thresholds.App.large_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.large_group

/-- info: 'Thresholds.App.ramsey_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.ramsey_group

/-- info: 'Thresholds.App.ramsey_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.ramsey_upper

/-- info: 'Thresholds.App.extremal_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.extremal_lower

/-- info: 'Thresholds.App.diagonal_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.diagonal_lower

/-- info: 'Thresholds.App.copies_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.copies_equiv

/-- info: 'Thresholds.App.copies_eq_ncard_images' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.copies_eq_ncard_images

/-- info: 'Thresholds.App.copies_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.copies_mul

/-- info: 'Thresholds.App.many_injections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.many_injections

/-- info: 'Thresholds.App.sample_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.sample_zero

/-- info: 'Thresholds.App.copy_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.copy_estimate

/-- info: 'Thresholds.App.budget_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.budget_lower

/-- info: 'Thresholds.App.budget_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.budget_limit

/-- info: 'Thresholds.App.budget_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.budget_eventually

/-- info: 'Thresholds.App.fixed_fallback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.fixed_fallback

/-- info: 'Thresholds.App.fixed_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.fixed_main

/-- info: 'Thresholds.App.fixed_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.fixed_host

/-- info: 'Thresholds.App.labelled_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.labelled_lower

/-- info: 'Thresholds.App.counting_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.counting_lower

/-- info: 'Thresholds.App.graph_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.graph_free

/-- info: 'Thresholds.App.graph_cliques' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.graph_cliques

/-- info: 'Thresholds.App.degree_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.degree_power

/-- info: 'Thresholds.App.lower_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.lower_moment

/-- info: 'Thresholds.App.clique_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.clique_upper

/-- info: 'Thresholds.App.clique_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.clique_lower

/-- info: 'Thresholds.App.clique_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.clique_order

/-- info: 'Thresholds.App.excludes_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.excludes_cone

/-- info: 'Thresholds.App.ramsey_excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.ramsey_excludes

/-- info: 'Thresholds.App.four_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.four_squares

/-- info: 'Thresholds.App.graph_budget_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.graph_budget_limit

/-- info: 'Thresholds.App.large_cliques' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.large_cliques


namespace Verification
open Thresholds.App

theorem empty_image {n : ℕ} (H : Host n) : copies (v := 0) ∅ H = 1 := by
  have h : copyImages (v := 0) ∅ H = {(∅, ∅)} := by
    ext y
    constructor
    · rintro ⟨f, _, rfl⟩
      simp [copyImage]
    · rintro rfl
      refine ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, by simp, ?_⟩
      simp [copyImage]
  rw [copies_eq_ncard_images, h, Set.ncard_singleton]

theorem isolated_vertex {n : ℕ} (H : Host n) : copies (v := 1) ∅ H = n := by
  let g := fun i : Fin n => (({i} : Finset (Fin n)), (∅ : Finset (Finset (Fin n))))
  have h : copyImages (v := 1) ∅ H = Set.range g := by
    ext y
    constructor
    · rintro ⟨f, _, rfl⟩
      refine ⟨f 0, ?_⟩
      simp [g, copyImage]
    · rintro ⟨i, rfl⟩
      refine ⟨⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩, by simp, ?_⟩
      simp [g, copyImage]
      rfl
  have hi : Function.Injective g := by
    intro i j he
    simpa [g] using congrArg Prod.fst he
  rw [copies_eq_ncard_images, h, Set.ncard_range_of_injective hi, Nat.card_fin]


theorem first_budget :
    Thresholds.Colour.level 2 2 = 1024 ∧ edgeBudget 2 2 = 20 := by
  norm_num [Thresholds.Colour.level, edgeBudget, Thresholds.Colour.budget]

end Verification


/-- info: 'Verification.empty_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.empty_image

/-- info: 'Verification.isolated_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.isolated_vertex

/-- info: 'Verification.first_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.first_budget

/-- info: 'Thresholds.Colour.field_of_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.field_of_size

/-- info: 'Thresholds.Colour.full_strong_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.full_strong_degree

/-- info: 'Thresholds.Off.paint_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.paint_uniform

/-- info: 'Thresholds.Off.paired_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.paired_card

/-- info: 'Thresholds.Off.vertices_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.vertices_card

/-- info: 'Thresholds.Off.walk_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.walk_count

/-- info: 'Thresholds.Off.single_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.single_zero

/-- info: 'Thresholds.Off.weight_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.weight_average

/-- info: 'Thresholds.Off.walk_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.walk_trace

/-- info: 'Thresholds.Off.trace_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.trace_test

/-- info: 'Thresholds.Off.moment_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.moment_bound

/-- info: 'Thresholds.Off.extract_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.extract_graph

/-- info: 'Thresholds.Off.controlled_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.controlled_graph

/-- info: 'Thresholds.Off.dense_of_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.dense_of_trace

/-- info: 'Thresholds.Off.container_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.container_count

/-- info: 'Thresholds.Off.shuffle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.shuffle

/-- info: 'Thresholds.Off.shuffle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.shuffle_bound

/-- info: 'Thresholds.Off.shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.shrink

/-- info: 'Thresholds.Off.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.radius

/-- info: 'Thresholds.Off.subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.subsequence

/-- info: 'Thresholds.Off.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.lower

/-- info: 'Thresholds.Off.witness_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.witness_iff

/-- info: 'Thresholds.Off.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.restrict

/-- info: 'Thresholds.Off.below_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.below_number

/-- info: 'Thresholds.Off.ramsey_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Off.ramsey_order

/-- info: 'Thresholds.Hard.sum_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Hard.sum_split

/-- info: 'Thresholds.Hard.Z_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Hard.Z_bounds

/-- info: 'Thresholds.Hard.total_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Hard.total_eq

/-- info: 'Thresholds.Hard.sparse_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Hard.sparse_mass

/-- info: 'Thresholds.Hard.local_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Hard.local_bound

/-- info: 'Thresholds.Hard.trim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Hard.trim

/-- info: 'Thresholds.Hard.global_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Hard.global_bound

/-- info: 'Thresholds.Hard.union_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Hard.union_sparse

/-- info: 'Thresholds.Hard.parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Hard.parameters

/-- info: 'Thresholds.Hard.independence_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Hard.independence_bound

/-- info: 'Thresholds.Hard.invert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Hard.invert

/-- info: 'Thresholds.Hard.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Hard.upper


noncomputable section
namespace Verification
open Thresholds Thresholds.Off Filter

/-- With no colours for the bipartite graph, all pairs have the clique colour. -/
theorem one_colour {n s t : ℕ} (hs : 2 ≤ s) : number 0 s t n = n := by
  have hiff (M : ℕ) : M < number 0 s t n ↔ M < n := by
    rw [below_number hs, ← witness_iff]
    constructor
    · rintro ⟨_,_,h⟩
      exact lt_of_not_ge fun hn => h (Fin.castLEEmb hn) (fun i => Fin.elim0 i)
    · intro hm
      refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      intro f _
      have h := Fintype.card_le_of_injective _ f.injective
      simp only [Fintype.card_fin] at h
      exact hm.not_ge h
  exact le_antisymm (le_of_not_gt fun h => lt_irrefl _ ((hiff n).mp h))
    (le_of_not_gt fun h => lt_irrefl _ ((hiff _).mpr h))

/-- The first s in the uniform proof and the first t above its stated threshold. -/
theorem first_off_diagonal :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * ((n:ℝ)/Real.log n)^2 ≤ number 3 2 1025 n ∧
        (number 3 2 1025 n : ℝ) ≤ C * ((n:ℝ)/Real.log n)^2 := by
  apply ramsey_order (by decide) (by decide)
  rw [← Colour.level_two (by decide : 2 ≤ 2), first_budget.1]
  decide

local notation "BinaryField" => GaloisField 2 16
local instance : Fintype BinaryField := Fintype.ofFinite _

theorem even_order {S d : ℕ} (hd : 2 ≤ d) (hl : 32 ≤ S) (hu : S ≤ 32767) :
    55 / 64 ≤ Clean.prob (Clean.good BinaryField d S S) := by
  have hq : Fintype.card BinaryField = 65536 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 16 (by decide)]
    decide
  apply le_trans _ (Clean.clean_success BinaryField hd hl le_rfl (by rw [hq]; omega)).1
  rw [hq, Nat.cast_ofNat, show Real.sqrt 65536 = 256 by
    norm_num [Real.sqrt_eq_iff_eq_sq]]
  norm_num

end Verification
end


/-- info: 'Verification.one_colour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.one_colour

/-- info: 'Verification.first_off_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.first_off_diagonal

/-- info: 'Verification.even_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.even_order

/-- info: 'Thresholds.Sided.pinned_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.pinned_card

/-- info: 'Thresholds.Sided.placement_mem' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.placement_mem

/-- info: 'Thresholds.Sided.placements_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.placements_card

/-- info: 'Thresholds.Sided.tuple_nat_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.tuple_nat_card

/-- info: 'Thresholds.Sided.fix_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.fix_card

/-- info: 'Thresholds.Sided.row_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.row_prob

/-- info: 'Thresholds.Sided.row_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.row_indep

/-- info: 'Thresholds.Sided.local_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.local_lemma

/-- info: 'Thresholds.Sided.avoid_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.avoid_local

/-- info: 'Thresholds.Sided.local_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.local_cost

/-- info: 'Thresholds.Sided.select_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.select_on

/-- info: 'Thresholds.Sided.workload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.workload

/-- info: 'Thresholds.Sided.local_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.local_array

/-- info: 'Thresholds.Sided.local_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.local_finite

/-- info: 'Thresholds.Sided.local_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.local_uniform

/-- info: 'Thresholds.Sided.local_z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.local_z

/-- info: 'Thresholds.Sided.partite_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.partite_local

/-- info: 'Thresholds.Sided.partite_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Sided.partite_uniform


namespace Verification
open Thresholds Thresholds.Sided Real

/-- Two base parts of order n², with the four edges of the square. -/
theorem enlarged_parts {ε : ℝ} (he : 0<ε) :
    ∃ X : ℝ, ∀ {n t : ℕ}, 1≤n → X ≤ (n:ℝ)^(1/(4:ℝ)) → sidedWidth 1 4 < t →
      ∀ F : Fin 4 ↪ Tuple (fun _ : Fin 2 => 2),
      ∃ H : Tuple (fun _ : Fin 2 => n^2) → Fin n → Prop,
        avoids_partite H F t ∧
        ∀ x, (1-ε) * (n:ℝ)^(1-1/(4:ℝ)) ≤ ({y | H x y}.ncard:ℝ) := by
  obtain ⟨X,hX⟩ := partite_local he
  refine ⟨X,?_⟩
  intro n t hn hx ht F
  have hv : ((∏ _ : Fin 2, (n^2)^(2-1:ℕ) : ℕ):ℝ) ≤ (n:ℝ)^((1:ℝ)*(4:ℕ)) := by
    rw [one_mul, rpow_natCast, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num [← pow_mul]
  have h1 : ((1:ℕ):ℝ) ≤ (n:ℝ)^(1/((4:ℕ):ℝ)) := by
    exact_mod_cast one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (by positivity : (0:ℝ) ≤ 1/((4:ℕ):ℝ))
  obtain ⟨H,hH,h,_⟩ := hX (v := fun _ => n^2) hn (by decide : 2 ≤ 4) le_rfl
    (Or.inl hv) (by simpa using hx) h1 (t := t) (by simpa using ht) F
  exact ⟨H,hH,fun x => by simpa using h x⟩

theorem square_many_rows {ε : ℝ} (he : 0<ε) :
    ∃ X : ℝ, ∀ {n t : ℕ}, 1≤n → X ≤ (n:ℝ)^(1/(2:ℝ)) → sidedWidth 1 2 < t →
      (1-ε) * (n:ℝ)^2 * (n:ℝ)^(1-1/(2:ℝ)) ≤ (z (n^2) n 2 t:ℝ) := by
  obtain ⟨X,hX⟩ := local_z he
  refine ⟨X,?_⟩
  intro n t hn hx ht
  have hm : ((n^2:ℕ):ℝ)^(2-1:ℕ) ≤ (n:ℝ)^((1:ℝ)*(2:ℕ)) := by
    rw [one_mul, rpow_natCast, Nat.cast_pow, show (2-1:ℕ) = 1 by rfl, pow_one]
  have hh : ((1:ℕ):ℝ) ≤ (n:ℝ)^(1/((2:ℕ):ℝ)) := by
    rw [Nat.cast_one]
    exact one_le_rpow (by exact_mod_cast hn) (by positivity)
  simpa using hX hn (by decide : 2 ≤ 2) le_rfl hm (by simpa using hx) hh
    (t := t) (by simpa using ht)

end Verification


/-- info: 'Verification.enlarged_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.enlarged_parts

/-- info: 'Verification.square_many_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.square_many_rows

/-- info: 'Thresholds.Colour.nice_failure_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.nice_failure_at

/-- info: 'Thresholds.Colour.vertex_errors_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Colour.vertex_errors_at

/-- info: 'Thresholds.App.fixed_main_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.fixed_main_at

/-- info: 'Thresholds.App.supports_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.supports_main

/-- info: 'Thresholds.App.counting_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.counting_of_support

/-- info: 'Thresholds.App.flex_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.flex_room

/-- info: 'Thresholds.App.flex_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.flex_parameters

/-- info: 'Thresholds.App.flex_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.flex_bound

/-- info: 'Thresholds.App.overhead_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.overhead_limit

/-- info: 'Thresholds.App.factor_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.factor_limit

/-- info: 'Thresholds.App.counting_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.counting_at

/-- info: 'Thresholds.App.flexible_counting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.flexible_counting

/-- info: 'Thresholds.App.pattern_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.pattern_bound

/-- info: 'Thresholds.App.subcubic_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.subcubic_level

/-- info: 'Thresholds.App.cubic_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.cubic_target

/-- info: 'Thresholds.App.flex_rows_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.flex_rows_limit

/-- info: 'Thresholds.App.cubic_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.cubic_room

/-- info: 'Thresholds.App.fine_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.fine_width

/-- info: 'Thresholds.App.cubic_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.cubic_log

/-- info: 'Thresholds.App.cubic_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.cubic_width

/-- info: 'Thresholds.App.cubic_counting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.cubic_counting

/-- info: 'Thresholds.App.cubic_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.cubic_eight

/-- info: 'Thresholds.App.base_eight_counting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.base_eight_counting



namespace Verification
open Thresholds Thresholds.App Filter

theorem zero_cubic : cubicBase 0 = graphScaleBase := by simp [cubicBase]

theorem cubic_graphs :
    ∀ᶠ S : ℕ in atTop, ∀ {v : ℕ} (J : Finset (Finset (Fin v))),
      (∀ e ∈ J, e.card = 2) → J.card = S^3 / 384 →
      ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∃ F : Host n, (∀ e, F e → e.card = 2) ∧ avoids F 2 S (8^S) ∧
        (1/(automorphisms J:ℝ)-ε)*(n:ℝ)^((v:ℝ) - (J.card:ℝ)/S) ≤ (copies J F:ℝ) := by
  filter_upwards [base_eight_counting (by decide : 2 ≤ 2)] with S h
  intro v J hJ he ε hε
  exact h le_rfl J hJ (by rw [he,mul_comm]; exact Nat.div_mul_le_self _ _) hε

end Verification


/-- info: 'Verification.zero_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.zero_cubic

/-- info: 'Verification.cubic_graphs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.cubic_graphs

/-- info: 'Thresholds.Partite.tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.tensor

/-- info: 'Thresholds.Partite.ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.ambient

/-- info: 'Thresholds.Partite.spoilt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.spoilt_bound

/-- info: 'Thresholds.Partite.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.charge

/-- info: 'Thresholds.Partite.part_possible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.part_possible

/-- info: 'Thresholds.Partite.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.restrict

/-- info: 'Thresholds.Partite.sample_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.sample_parts

/-- info: 'Thresholds.Partite.floor_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.floor_transfer

/-- info: 'Thresholds.Partite.large_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.large_group

/-- info: 'Thresholds.Partite.image_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.image_edges

/-- info: 'Thresholds.Partite.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.excludes

/-- info: 'Thresholds.Partite.smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.smaller

/-- info: 'Thresholds.Partite.complete_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.complete_card

/-- info: 'Thresholds.Partite.complete_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.complete_uniform

/-- info: 'Thresholds.Partite.complete_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.complete_bounded

/-- info: 'Thresholds.Partite.complete_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.complete_lower

/-- info: 'Thresholds.Partite.level_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.level_upper

/-- info: 'Thresholds.Partite.level_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.level_rate

/-- info: 'Thresholds.Partite.sublinear_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.sublinear_level

/-- info: 'Thresholds.Partite.complete_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.complete_iff


namespace Verification
open Thresholds.Partite Filter Thresholds

theorem square_classes (J : ℕ) :
    bounded (complete (fun _ : Fin 2 => 2)) 3 J ↔ 2 ≤ J := by
  simpa using (complete_iff (u := fun _ : Fin 2 => 2) (J := J) (by simp))

theorem square_cone {h t : ℕ} (hh : 0 < h) (ht : h^4 * level 3 4 2 < t)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ H : App.Host n, (∀ f, H f → f.card = 3) ∧
      ¬ App.containsCone H (complete (fun _ : Fin 2 => 2)) t ∧
      ((h:ℝ)*3^((1:ℝ)/4-3)-ε)*(n:ℝ)^((3:ℝ)-1/4) ≤ (App.edges H 3:ℝ) := by
  have hl := complete_lower (u := fun _ : Fin 2 => 2) (by simp) (J := 2)
    (by simp) (S := 4) (by decide) (by decide)
    (by norm_num [Finset.prod_const]) (by simp) hh ht he
  simpa using hl

end Verification


/-- info: 'Verification.square_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.square_classes

/-- info: 'Verification.square_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.square_cone

/-- info: 'Thresholds.Multi.link_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.link_count

/-- info: 'Thresholds.Multi.link_count_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.link_count_eq

/-- info: 'Thresholds.Multi.link_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.link_zero

/-- info: 'Thresholds.Multi.degree_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.degree_count

/-- info: 'Thresholds.Multi.peel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.peel

/-- info: 'Thresholds.Multi.labelled_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.labelled_count

/-- info: 'Thresholds.Multi.labelled_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.labelled_card

/-- info: 'Thresholds.Multi.labelled_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.labelled_uniform

/-- info: 'Thresholds.Multi.zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.zero_iff

/-- info: 'Thresholds.Multi.box_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.box_covers

/-- info: 'Thresholds.Multi.vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.vertices

/-- info: 'Thresholds.Multi.box_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.box_edges

/-- info: 'Thresholds.Multi.box_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.box_uniform

/-- info: 'Thresholds.Multi.moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.moment

/-- info: 'Thresholds.Multi.allowed_of_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.allowed_of_match

/-- info: 'Thresholds.Multi.inductive_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.inductive_bound

/-- info: 'Thresholds.Multi.allowed_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.allowed_size

/-- info: 'Thresholds.Multi.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.upper

/-- info: 'Thresholds.Multi.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.lower

/-- info: 'Thresholds.Multi.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.combine

/-- info: 'Thresholds.Multi.box_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.box_order

/-- info: 'Thresholds.Multi.matched_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.matched_order


namespace Verification
open Thresholds Thresholds.Multi

theorem matching_endpoint {t : ℕ} (ht : Colour.level 3 4 < t) :
    order (fun _ : Fin 2 => 2) (fun _ => 2) 2 t :=
  matched_order (by decide) (by simp) (S := 4) (by decide)
    (by norm_num [Finset.prod_const]) (by simp) (by simp) ht

theorem unmatched {t : ℕ} (ht : Colour.level 3 12 < t) :
    order ![2,4] ![2,6] 3 t ∧ exponent ![2,4] ![2,6] 3 = 7 := by
  have ha : allowed ![2,4] ![2,6] 3 := by
    norm_num [allowed,tail,product,Fin.prod_univ_succ,Fin.sum_univ_succ]
  refine ⟨box_order (by decide) ?_ (by decide : 2 ≤ 12) ?_ ha ht,?_⟩
  · intro i
    fin_cases i <;> decide
  · norm_num [Fin.prod_univ_succ]
  · norm_num [exponent,volume,product,penalty,Fin.sum_univ_succ,Fin.prod_univ_succ]

end Verification


/-- info: 'Verification.matching_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.matching_endpoint

/-- info: 'Verification.unmatched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.unmatched

/-- info: 'Thresholds.App.many_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.many_events

/-- info: 'Thresholds.App.kernel_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.kernel_lower

/-- info: 'Thresholds.App.palette_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.palette_lower

/-- info: 'Thresholds.Partite.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.pull

/-- info: 'Thresholds.Partite.avoid_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.avoid_group

/-- info: 'Thresholds.Partite.floor_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.floor_scale

/-- info: 'Thresholds.Partite.part_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.part_draw

/-- info: 'Thresholds.Partite.many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.many

/-- info: 'Thresholds.Partite.occurrences_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.occurrences_limit

/-- info: 'Thresholds.Partite.occurrence_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.occurrence_le

/-- info: 'Thresholds.Partite.box_partite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.box_partite

/-- info: 'Thresholds.Partite.samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.samples

/-- info: 'Thresholds.Partite.partite_counting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.partite_counting

/-- info: 'Thresholds.Multi.partite_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.partite_order


namespace Verification
open Thresholds Thresholds.Multi

theorem balanced_three {k t : ℕ} (hk : 2 ≤ k) (ht : Partite.level 3 (k^2) k < t) :
    order (fun _ : Fin 2 => k) (fun _ => k) k t ∧
      exponent (fun _ : Fin 2 => k) (fun _ => k) k = 2*(k:ℝ) := by
  have hp : 0 < k := by omega
  refine ⟨partite_order (by decide) (fun _ => hp) (by nlinarith : 2 ≤ k^2)
    (by simp) (fun _ => le_rfl) (by nlinarith)
    (allowed_of_match (fun _ => le_rfl) (fun _ => le_rfl)) ht,?_⟩
  simp [exponent,volume,penalty,product]
  field_simp
  ring

theorem repeated_coordinate {K : Type} [Field K] [Fintype K] (C : Set K) (hc : 0 ∈ C)
    (hq : C.ncard^2 ≤ Fintype.card K) :
    (C.ncard:ℝ)^2 * (Fintype.card K:ℝ)^(-(2:ℝ)) ≤ Clean.prob C := by
  let f : K →ₗ[K] (Fin 2 → K) := LinearMap.pi (fun _ => LinearMap.id)
  simpa [f] using App.palette_lower f C hc (by simpa using hq)

end Verification


/-- info: 'Verification.balanced_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.balanced_three

/-- info: 'Verification.repeated_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.repeated_coordinate

/-- info: 'Thresholds.App.prune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.prune

/-- info: 'Thresholds.App.prune_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.prune_ordinary

/-- info: 'Thresholds.App.restrict_copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.restrict_copies

/-- info: 'Thresholds.App.prune_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.prune_estimate

/-- info: 'Thresholds.App.density_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.density_choice

/-- info: 'Thresholds.App.ordinary_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.ordinary_available

/-- info: 'Thresholds.App.parts_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.parts_available

/-- info: 'Thresholds.App.palette_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.palette_sizes

/-- info: 'Thresholds.App.growing_palette' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.growing_palette

/-- info: 'Thresholds.App.growing_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.growing_lower

/-- info: 'Thresholds.Partite.prune_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.prune_parts

/-- info: 'Thresholds.Partite.samples_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.samples_uniform

/-- info: 'Thresholds.Partite.counting_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Partite.counting_uniform

/-- info: 'Thresholds.Multi.moment_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.moment_uniform

/-- info: 'Thresholds.Multi.inductive_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.inductive_uniform

/-- info: 'Thresholds.App.cone_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.cone_mono

/-- info: 'Thresholds.Multi.upper_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.upper_uniform

/-- info: 'Thresholds.Multi.growing_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.growing_box

/-- info: 'Thresholds.Multi.uniform_of_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.uniform_of_first

/-- info: 'Thresholds.Multi.uniform_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.uniform_order


namespace Verification
open Thresholds Thresholds.Multi

theorem uniform_balanced {k : ℕ} (hk : 2 ≤ k) :
    Multi.uniform (fun _ : Fin 2 => k) (fun _ => k) k (Partite.level 3 (k^2) k) ∧
      penalty (fun _ : Fin 2 => k) (fun _ => k) k = k ∧
      exponent (fun _ : Fin 2 => k) (fun _ => k) k = 2*(k:ℝ) := by
  have hp : 0 < k := by omega
  refine ⟨uniform_order (by decide) (fun _ => hp) (by nlinarith : 2 ≤ k^2)
    (by simp) (fun _ => le_rfl) (by nlinarith)
    (allowed_of_match (fun _ => le_rfl) (fun _ => le_rfl)),?_,
    (balanced_three (t := Partite.level 3 (k^2) k+1) hk (Nat.lt_succ_self _)).2⟩
  simp [penalty,product]
  field_simp

theorem uniform_unmatched :
    Multi.uniform ![2,4] ![2,6] 3 (Partite.level 3 12 6) ∧
      penalty ![2,4] ![2,6] 3 = 2 ∧ exponent ![2,4] ![2,6] 3 = 7 := by
  have ha : allowed ![2,4] ![2,6] 3 := by
    norm_num [allowed,tail,product,Fin.prod_univ_succ,Fin.sum_univ_succ]
  refine ⟨uniform_order (by decide) ?_ (by decide : 2 ≤ 12) ?_ ?_ (by decide) ha,?_⟩
  · intro i
    fin_cases i <;> decide
  · norm_num [Fin.prod_univ_succ]
  · intro i
    fin_cases i <;> decide
  · norm_num [exponent,volume,product,penalty,Fin.sum_univ_succ,Fin.prod_univ_succ]

end Verification


/-- info: 'Verification.uniform_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.uniform_balanced

/-- info: 'Verification.uniform_unmatched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.uniform_unmatched

/-- info: 'Thresholds.Multi.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.single

/-- info: 'Thresholds.Multi.link_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.link_bound

/-- info: 'Thresholds.Multi.volume_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.volume_step

/-- info: 'Thresholds.Multi.penalty_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.penalty_step

/-- info: 'Thresholds.Multi.sharp_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.sharp_moment

/-- info: 'Thresholds.Multi.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.scale_pos

/-- info: 'Thresholds.Multi.scale_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.scale_pow

/-- info: 'Thresholds.Multi.step_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.step_slack

/-- info: 'Thresholds.Multi.step_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.step_moment

/-- info: 'Thresholds.Multi.room_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.room_mono

/-- info: 'Thresholds.Multi.sharp_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.sharp_count

/-- info: 'Thresholds.Multi.admissible.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.admissible.le

/-- info: 'Thresholds.Multi.admissible_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.admissible_zero

/-- info: 'Thresholds.Multi.admissible.room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.admissible.room

/-- info: 'Thresholds.Multi.aut_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.aut_pos

/-- info: 'Thresholds.Multi.sharp_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.sharp_upper

/-- info: 'Thresholds.Multi.sharp_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.sharp_lower

/-- info: 'Thresholds.Multi.leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.leading

/-- info: 'Thresholds.Multi.logarithmic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.logarithmic

/-- info: 'Thresholds.Multi.interior_of_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.interior_of_match

/-- info: 'Thresholds.Multi.interior.room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.interior.room

/-- info: 'Thresholds.Multi.fixed_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.fixed_factorial

/-- info: 'Thresholds.App.product_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.product_prob

/-- info: 'Thresholds.App.image_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.image_prob

/-- info: 'Thresholds.App.tail_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.tail_decay

/-- info: 'Thresholds.App.random_palette' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.random_palette

/-- info: 'Thresholds.App.random_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.random_lower

/-- info: 'Thresholds.App.neighbour_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.neighbour_tail

/-- info: 'Thresholds.App.avoids_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.avoids_tail

/-- info: 'Thresholds.App.word_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.App.word_tail


namespace Verification
open Thresholds Thresholds.Multi Filter

theorem logarithmic_balanced {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, t ≤ n → C * Real.log n ≤ t →
      sharp (fun _ : Fin 2 => k) (fun _ => k) k n t ε := by
  exact logarithmic (by decide) (fun _ => by omega)
    (by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]; nlinarith)
    (allowed_of_match (fun _ => le_rfl) (fun _ => le_rfl)) he

theorem power_range {ε : ℝ} (he : 0 < ε) :
    ¬ allowed ![1,2] ![2,2] 3 ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, t ≤ n →
      C * max (Real.log n) ((n:ℝ)^((1:ℝ)/3)) ≤ t → sharp ![1,2] ![2,2] 3 n t ε) := by
  constructor
  · norm_num [allowed,tail,product,Fin.prod_univ_succ]
  · apply leading (by decide) _ _ (by norm_num : (0:ℝ) ≤ 1/3) _ he
    · intro i
      fin_cases i <;> decide
    · norm_num [Fin.prod_univ_succ]
    · norm_num [admissible,penalty,tail,product,Fin.prod_univ_succ]

theorem fixed_boundary {t : ℕ} (ht : 3 < t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : App.Host n, ¬ App.containsCone G (Partite.complete ![2,6]) t →
      (images ![2,4] 3 G:ℝ) ≤ (1+ε)/aut ![2,4] 3 *
        (((t-1).descFactorial 3:ℕ):ℝ)^((2:ℝ)/3) * (n:ℝ)^(7:ℝ) := by
  have hi : interior ![2,4] ![2,6] 3 := by
    norm_num [Multi.interior,penalty,tail,product,Fin.prod_univ_succ]
  have hs : ∀ i, 0 < ![2,6] i := by intro i; fin_cases i <;> decide
  have hu : ∀ i, ![2,4] i ≤ ![2,6] i := by intro i; fin_cases i <;> decide
  have hp : penalty ![2,4] ![2,6] 1 = (2:ℝ)/3 := by
    norm_num [penalty,product,Fin.prod_univ_succ]
  simpa only [hp,uniform_unmatched.2.2] using fixed_factorial hs hu (by decide) ht hi he

end Verification


/-- info: 'Verification.logarithmic_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.logarithmic_balanced

/-- info: 'Verification.power_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.power_range

/-- info: 'Verification.fixed_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.fixed_boundary

/-- info: 'Thresholds.Multi.star_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.star_free

/-- info: 'Thresholds.Multi.star_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.star_count

/-- info: 'Thresholds.Multi.shifted_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.shifted_factorial

/-- info: 'Thresholds.Multi.overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.overflow

/-- info: 'Thresholds.Multi.overflow_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.overflow_count

/-- info: 'Thresholds.Multi.tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.tangent

/-- info: 'Thresholds.Multi.slope_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.slope_bounds

/-- info: 'Thresholds.Multi.intercept_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.intercept_ge

/-- info: 'Thresholds.Multi.envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.envelope

/-- info: 'Thresholds.Multi.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.cutoff

/-- info: 'Thresholds.Multi.log_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.log_power

/-- info: 'Thresholds.Multi.tail_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.tail_scale

/-- info: 'Thresholds.Multi.transition_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.transition_scale

/-- info: 'Thresholds.Multi.aut_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.aut_lower

/-- info: 'Thresholds.Multi.aut_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.aut_eq

/-- info: 'Thresholds.Multi.images_aut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.images_aut

/-- info: 'Thresholds.Multi.centre_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.centre_ge

/-- info: 'Thresholds.Multi.centre_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.centre_lower

/-- info: 'Thresholds.Multi.transition_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.transition_lower

/-- info: 'Thresholds.Multi.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.residual

/-- info: 'Thresholds.Multi.transition_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.transition_upper

/-- info: 'Thresholds.Multi.critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.critical

/-- info: 'Thresholds.Multi.below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.below


namespace Verification
open Thresholds Thresholds.Multi Filter

theorem critical_three : transition ![1,2] ![2,2] 3 (1/3) := by
  refine critical ?_ ?_ ?_ (by decide) (by decide) (β := 0) le_rfl
    (by norm_num) (by norm_num) ?_ ?_
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide
  · norm_num [Fin.prod_univ_succ]
  · norm_num [penalty,tail,product,Fin.prod_univ_succ]
  · norm_num [admissible,tail,penalty,product,Fin.prod_univ_succ]

theorem critical_symmetry : aut ![1,2] 3 = 12 := by
  have hu : ∀ i, 0 < ![1,2] i := by intro i; fin_cases i <;> decide
  have hi : Function.Injective (![1,2] : Fin 2 → ℕ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hn : ∀ i, ![1,2] i ≠ 3 := by intro i; fin_cases i <;> decide
  rw [aut_eq hu (by decide) hi hn]
  norm_num [Nat.factorial,Fin.prod_univ_succ]

theorem below_three {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 2 ≤ t → t ≤ n →
      (t:ℝ) ≤ δ*(n:ℝ)^((1:ℝ)/3) → starSharp ![1,2] ![2,2] 3 n t ε := by
  apply below critical_three (by decide) (by decide) _ he
  norm_num [penalty,tail,product,Fin.prod_univ_succ]

end Verification


/-- info: 'Verification.critical_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.critical_three

/-- info: 'Verification.critical_symmetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.critical_symmetry

/-- info: 'Verification.below_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.below_three

/-- info: 'Thresholds.Window.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.budget

/-- info: 'Thresholds.Window.convex_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.convex_total

/-- info: 'Thresholds.Window.normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.normalize

/-- info: 'Thresholds.Window.dense_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.dense_bound

/-- info: 'Thresholds.Window.pure_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.pure_le

/-- info: 'Thresholds.Window.low_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.low_difference

/-- info: 'Thresholds.Window.graph_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.graph_count

/-- info: 'Thresholds.Window.graph_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.graph_sparse

/-- info: 'Thresholds.Window.heavy_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.heavy_sum

/-- info: 'Thresholds.Window.large_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.large_card

/-- info: 'Thresholds.Window.part_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.part_sum

/-- info: 'Thresholds.Window.marked_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.marked_bound

/-- info: 'Thresholds.Window.factorial_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.factorial_bound

/-- info: 'Thresholds.Window.sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.sum_bound

/-- info: 'Thresholds.Window.large_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.large_cost

/-- info: 'Thresholds.Window.tune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.tune

/-- info: 'Thresholds.Multi.middle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.middle_bound

/-- info: 'Thresholds.Window.split_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.split_count

/-- info: 'Thresholds.Window.pure_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.pure_sum

/-- info: 'Thresholds.Window.low_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.low_sum

/-- info: 'Thresholds.Window.normalized_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.normalized_mean

/-- info: 'Thresholds.Window.part_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.part_sparse

/-- info: 'Thresholds.Window.rows_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.rows_part

/-- info: 'Thresholds.Window.count_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.count_part

/-- info: 'Thresholds.Window.tuple_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.tuple_card

/-- info: 'Thresholds.Multi.volume_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.volume_perm

/-- info: 'Thresholds.Multi.count_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.count_perm

/-- info: 'Thresholds.Window.power_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.power_sum

/-- info: 'Thresholds.Window.row_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.row_moment

/-- info: 'Thresholds.Window.excess' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.excess

/-- info: 'Thresholds.Window.scaled_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.scaled_mean

/-- info: 'Thresholds.Window.scaled_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.scaled_power

/-- info: 'Thresholds.Window.scale_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.scale_ge

/-- info: 'Thresholds.Window.rows_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.rows_step

/-- info: 'Thresholds.Window.card_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.card_bound

/-- info: 'Thresholds.Window.cols_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.cols_bound

/-- info: 'Thresholds.Window.cols_part_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.cols_part_le

/-- info: 'Thresholds.Window.small_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.small_cost

/-- info: 'Thresholds.Window.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.charged

/-- info: 'Thresholds.Window.low_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.low_moment

/-- info: 'Thresholds.Window.low_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.low_bound

/-- info: 'Thresholds.Window.count_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.count_step

/-- info: 'Thresholds.Window.count_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.count_zero

/-- info: 'Thresholds.Window.step_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.step_sparse

/-- info: 'Thresholds.Window.count_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.count_columns

/-- info: 'Thresholds.Window.count_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.count_rows

/-- info: 'Thresholds.Window.count_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.count_sparse

/-- info: 'Thresholds.Multi.window_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.window_upper

/-- info: 'Thresholds.Multi.matched_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Multi.matched_window

/-- info: 'Thresholds.Window.truncate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.truncate

/-- info: 'Thresholds.Window.truncated_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.truncated_sum

/-- info: 'Thresholds.Window.unit_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.unit_bounds

/-- info: 'Thresholds.Window.weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.weight

/-- info: 'Thresholds.Window.unit_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.unit_small

/-- info: 'Thresholds.Window.split_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.split_sharp

/-- info: 'Thresholds.Window.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Window.upper


namespace Verification
open Thresholds Thresholds.Multi Filter

theorem window_graph {a b s : ℕ} (hb : 1 ≤ b) (hs : b < s) (ha : s < a) :
    window ![b] ![s] a := by
  refine matched_window hb hs ha ?_ ?_
  · intro i; fin_cases i; exact le_rfl
  · funext i; exact Fin.elim0 i

theorem window_repeated : window ![2,4,4] ![3,4,4] 5 := by
  refine matched_window (by decide) (by decide) (by decide) ?_ ?_
  · intro i; fin_cases i <;> decide
  · funext i; fin_cases i <;> rfl

theorem window_three (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 2 ≤ t → t ≤ n →
      let M := max 1 (((t:ℝ)/(n:ℝ)^((1:ℝ)/3))^((3:ℝ)/2))
      (∃ H : App.Host n, (∀ e, H e → e.card = 3) ∧
        ¬ App.containsCone H (Partite.complete ![2,2]) t ∧
        (1-ε)*M*(n:ℝ)^5/12 ≤ (images ![1,2] 3 H:ℝ)) ∧
      ∀ H : App.Host n, ¬ App.containsCone H (Partite.complete ![2,2]) t →
        (images ![1,2] 3 H:ℝ) ≤ (1+ε)*M*(n:ℝ)^5/12 := by
  have hw : window ![1,2] ![2,2] 3 := by
    refine matched_window (by decide) (by decide) (by decide) ?_ ?_
    · intro i; fin_cases i <;> decide
    · funext i; fin_cases i; rfl
  filter_upwards [hw ε he] with n hn
  intro t ht ht'
  have e := hn t ht ht'
  have vol : volume (tail ![1,2]) 3 = 5 := by decide
  have value : Window.main 2 1 3 n t = max 1 (((t:ℝ)/(n:ℝ)^((1:ℝ)/3))^((3:ℝ)/2)) := by
    norm_num [Window.main,Window.ratio,Nat.descFactorial]
  dsimp only [Matrix.cons_val_zero] at e
  rw [critical_symmetry,vol,value] at e
  obtain ⟨⟨G,hG,hf,hc⟩,hh⟩ := e
  exact ⟨⟨G,hG,hf,(div_le_iff₀ (by norm_num : (0:ℝ)<12)).mpr hc⟩,
    fun H hH => (le_div_iff₀ (by norm_num : (0:ℝ)<12)).mpr (hh H hH)⟩

end Verification


/-- info: 'Verification.window_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.window_graph

/-- info: 'Verification.window_repeated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.window_repeated

/-- info: 'Verification.window_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verification.window_three

/-- info: 'Thresholds.Paper.extremal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.extremal

/-- info: 'Thresholds.Paper.diagonal_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.diagonal_least

/-- info: 'Thresholds.Paper.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.diagonal

/-- info: 'Thresholds.Paper.copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.copies

/-- info: 'Thresholds.Paper.clique_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.clique_order

/-- info: 'Thresholds.Paper.off_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.off_diagonal

/-- info: 'Thresholds.Paper.flag_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.flag_count

/-- info: 'Thresholds.Paper.clean_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.clean_uniform

/-- info: 'Thresholds.Paper.good_iff_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.good_iff_exact

/-- info: 'Thresholds.Paper.aux_thesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.aux_thesis

/-- info: 'Thresholds.Paper.rank_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.rank_union

/-- info: 'Thresholds.Paper.barrier_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.barrier_literal

/-- info: 'Thresholds.Paper.intersection_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.intersection_exact

/-- info: 'Thresholds.Paper.matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.matrix

/-- info: 'Thresholds.Paper.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.ordinary

/-- info: 'Thresholds.Paper.colouring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.colouring

/-- info: 'Thresholds.Paper.sided_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.sided_product

/-- info: 'Thresholds.Paper.extension_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.extension_size

/-- info: 'Thresholds.Paper.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.terminal

/-- info: 'Thresholds.Paper.graph_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.graph_level

/-- info: 'Thresholds.Paper.partite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thresholds.Paper.partite

