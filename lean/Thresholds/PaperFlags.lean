import Thresholds.Clean

/-! The weighted flag count for every positive length and simultaneous
probability and relative-size tolerances for the retained set. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Paper
open Module Real

private theorem tiny_flags {K : Type*} [Field K] [Fintype K] {l : ℕ}
    (hl : 0 < l) (hs : l < 4) {a : Fin l → K} (ha : ∀ i, a i ≠ 0)
    (k c Δ : ℕ) :
    ((Flag.flags a k c Δ).ncard : ℝ) ≤
      (Fintype.card K : ℝ) ^ Flag.mainExponent l k c Δ := by
  by_cases h : (Flag.flags a k c Δ).Nonempty
  case neg =>
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty, Nat.cast_zero]
    positivity
  let L := Submodule.span K ({1} : Set (Fin l → K))
  have hL : finrank K L = 1 := by
    apply finrank_span_singleton
    intro hz
    exact one_ne_zero (congrFun hz ⟨0, hl⟩)
  have hsub : Flag.flags a k c Δ ⊆ {(L,L)} := by
    rintro ⟨U,V⟩ hf
    have hflag : Flag.IsFlag a U V := hf.1
    obtain ⟨hu,huv,hv,_,_⟩ := Flag.flag_dims ha hflag hl
    have hle : L ≤ U := (Submodule.span_singleton_le_iff_mem _ _).mpr hflag.1
    have hu' := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hv' := Submodule.eq_of_le_of_finrank_eq hflag.2.1 (by omega)
    exact Prod.ext hu'.symm (hu'.trans hv').symm
  have hcard : (Flag.flags a k c Δ).ncard ≤ 1 := by
    simpa using Set.ncard_le_ncard hsub
  apply le_trans (b := (1 : ℝ)) (by exact_mod_cast hcard)
  apply Real.one_le_rpow (by exact_mod_cast (Fintype.one_lt_card (α := K)).le)
  obtain ⟨f,hf⟩ := h
  obtain ⟨_,hkc,hc,_,hΔ⟩ := Flag.flag_dims ha hf.1 hl
  rw [hf.2.1, hf.2.2.1] at hkc
  rw [hf.2.2.1] at hc
  rw [hf.2.2.2, hf.2.2.1] at hΔ
  have hc' : (c : ℝ) ≤ l / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show c * 2 ≤ l by omega)
  have hΔ' : (Δ : ℝ) + c ≤ l := by exact_mod_cast hΔ
  exact flag_main_nonneg (D := (l : ℝ) / 2) (by positivity) (Nat.cast_nonneg k)
    (sub_nonneg.mpr ((Nat.cast_le.mpr hkc).trans hc')) (sub_nonneg.mpr hc')
    (by linarith only [hΔ'])

/-- Lemma 9 for a weighted diagonal form. The dimensions are arbitrary.
Below length four the unique possible pair is the line of constants twice. -/
theorem flag_count {K : Type*} [Field K] [Fintype K] {l : ℕ}
    (hl : 0 < l) (hq : 2 * l < Fintype.card K)
    {a : Fin l → K} (ha : ∀ i, a i ≠ 0) (k c Δ : ℕ) :
    let D := (l : ℝ) / 2
    let A := D - k
    let ε := D - c
    let E := if l < 4 then (0 : ℝ) else if l < 100 then (l : ℝ)^2 / 2 + 2
      else 181 / 20 * l * √(l : ℝ)
    (({f : Flag.Space K l × Flag.Space K l |
      (1 : Fin l → K) ∈ f.1 ∧ f.1 ≤ f.2 ∧
      (∀ x ∈ f.2, ∀ y ∈ f.2, ∑ i, a i * x i * y i = 0) ∧
      (∀ x ∈ f.1, ∀ y ∈ f.1, ∀ z ∈ f.1, ∑ i, a i * x i * y i * z i = 0) ∧
      finrank K f.1 = k ∧ finrank K f.2 = c ∧ finrank K (Flag.orth a (f.1 * f.2)) = Δ
      } : Set _).ncard : ℝ) ≤
    (Fintype.card K : ℝ) ^
      (k * A + A^2 / 2 + 3 * D * ε - max (Δ - 3 * ε) 0 / (2 * D) * A * min (k : ℝ) A + E) := by
  intro D A ε E
  refine le_trans (b := ((Flag.flags a k c Δ).ncard : ℝ)) ?_ ?_
  · apply le_of_eq
    congr 2
    ext f
    have hv : f.2 ≤ Flag.orth a f.2 ↔ (∀ x ∈ f.2, ∀ y ∈ f.2, ∑ i, a i * x i * y i = 0) :=
      Iff.rfl
    simp only [Flag.flags, Flag.IsFlag, Set.mem_ofPred_eq, Submodule.mul_le, hv,
      Flag.mem_orth,
      Flag.dot, Pi.mul_apply, mul_assoc, and_assoc]
  · change _ ≤ (Fintype.card K : ℝ) ^ (Flag.mainExponent l k c Δ + E)
    by_cases hs : l < 4
    · rw [show E = 0 from ite_eq_left hs, add_zero]
      exact tiny_flags hl hs ha k c Δ
    unfold E
    rw [ite_eq_right hs]
    by_cases ht : l < 100
    · rw [ite_eq_left ht]
      simpa only [circuitEta, ite_eq_left (by exact_mod_cast ht : (l : ℝ) < 100)] using
        Flag.flag_count (le_of_not_gt hs) hq ha k c Δ
    rw [ite_eq_right ht]
    exact Flag.flag_long (le_of_not_gt ht) hq ha k c Δ

open Clean in
/-- Lemma 10. One cutoff works for every field and all admissible d, S and J.
Both the relative size tolerance and the failure probability are bounded by ε. -/
theorem clean_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ Q : ℕ, (Q : ℝ) ≤ (36 / ε)^2 + 1 ∧
    ∀ (K : Type*) [Field K] [Fintype K] (d S J : ℕ),
      Q ≤ Fintype.card K → 2 ≤ d → 32 ≤ S → J ≤ S → 2*S < Fintype.card K →
      let q : ℝ := Fintype.card K
      let w := extensionRows d S
      let L := cubicRows J + w
      let B := yCount S J
      let e : Fin w → Fin L := Fin.natAdd (cubicRows J)
      let H := polyH K B e
      let φ := (polyEval K L B).toLinearMap
      let U := family (lowerCuts J) (polyC K L B) (afterFirst K B S (mainTarget d S) e)
      1 - ε < prob {ω : ∀ i, ↥(U i) | ∃ Y : Set (Point K L B),
        (∀ x ∈ Y, ∀ i, φ (ω i).val x = 0) ∧
        |(Y.ncard : ℝ) - q^S| ≤ ε * q^S ∧
        ∀ m : ℕ, m ≤ J → ∀ f : Fin m → Point K L B, Function.Injective f →
          (∀ i, f i ∈ Y) →
          LinearIndependent K (fun i => (LinearMap.proj (f i)).comp (φ.comp H.subtype))} := by
  refine ⟨⌊(36 / ε)^2⌋₊ + 1, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  intro K _ _ d S J hQ hd hS hJ hq q w L B e H φ U
  have hQ' : (36 / ε)^2 < q := by
    apply lt_of_lt_of_le (Nat.lt_floor_add_one _)
    unfold q
    exact_mod_cast hQ
  have hq₀ : 0 < q := lt_of_le_of_lt (sq_nonneg _) hQ'
  have h36 : 36 / √q < ε := by
    apply (div_lt_iff₀ (by positivity : 0 < √q)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (Real.lt_sqrt_of_sq_lt hQ')
  have hsize : 2 * q^S / √q ≤ ε * q^S := by
    rw [mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 36)
      (sqrt_nonneg q)).trans h36.le
  have hlower : 1 - ε < prob (good K d S J) :=
    (sub_lt_sub_left h36 1).trans_le (clean_success K hd hS hJ hq).1
  let : ∀ i, Finite (U i) := by
    rintro (i|i)
    · exact (Module.finite_of_finite K : Finite (polyC K L B))
    · exact (Module.finite_of_finite K : Finite (afterFirst K B S (mainTarget d S) e i))
  apply hlower.trans_le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro ω ⟨Y, hY, hcard, hind⟩
  exact ⟨Y, hY, hcard.trans hsize, hind⟩

end Thresholds.Paper
end
