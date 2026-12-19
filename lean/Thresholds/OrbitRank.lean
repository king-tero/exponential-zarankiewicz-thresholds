import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo

open Module

variable {L σ : Type*} [Field L] [Fintype σ]

private def evaluation (K : Type*) [Field K] [Algebra K L] (V : Set (σ → L)) :
    (σ → K) →ₗ[K] (V → L) :=
  Fintype.linearCombination K (fun i (x : V) => x.val i)

def ann (K : Type*) [Field K] [Algebra K L] (V : Set (σ → L)) :
    Submodule K (σ → K) :=
  (evaluation K V).ker

variable {K : Type*} [Field K] [Algebra K L] {V : Set (σ → L)}

private theorem evaluation_apply (a : σ → K) (x : V) :
    evaluation K V a x = ∑ i, algebraMap K L (a i) * x.val i := by
  simp [evaluation, Fintype.linearCombination_apply, Finset.sum_apply, Algebra.smul_def]

@[simp] theorem mem_ann {a : σ → K} :
    a ∈ ann K V ↔ ∀ x ∈ V, ∑ i, algebraMap K L (a i) * x i = 0 := by
  rw [ann, LinearMap.mem_ker, funext_iff]
  simp only [evaluation_apply, Pi.zero_apply, Subtype.forall]

variable [Fintype K]
open Polynomial in
private theorem frobenius_fixed {z : L} (h : FiniteField.frobeniusAlgHom K L z = z) :
    ∃ a : K, algebraMap K L a = z := by
  have hs : (X ^ Fintype.card K - X : K[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, ← Finset.card_def,
      Finset.card_univ, FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
  change z ^ Fintype.card K = z at h
  apply hs.mem_range_of_isRoot (i := algebraMap K L)
    (FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card)
  simp [Polynomial.IsRoot, h]


variable [IsAlgClosed L]

/-- A shortest normalized relation between equivariant functions descends to the fixed field. -/
private theorem independent_of_frobenius {ι T : Type*} {v : ι → T → L}
    (hv : LinearIndependent K v) (F : T → T)
    (hF : ∀ i x, v i (F x) = FiniteField.frobeniusAlgHom K L (v i x)) :
    LinearIndependent L v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s
  refine Finset.strongInductionOn s ?_
  · intro s ih c hc i hi
    by_contra hci
    let a := fun j => (c i)⁻¹ * c j
    have hai : a i = 1 := inv_mul_cancel₀ hci
    have ha : ∑ j ∈ s, a j • v j = 0 := by
      simp only [a, mul_smul, ← Finset.smul_sum, hc, smul_zero]
    let φ := FiniteField.frobeniusAlgHom K L
    have hφ : Function.Injective φ := φ.injective
    choose r hr using fun j => IsAlgClosed.exists_pow_nat_eq (a j) (Fintype.card_pos (α := K))
    have hr' (j) : φ (r j) = a j := hr j
    have hri : r i = 1 := hφ (by rw [hr', hai, map_one])
    have hroot : ∑ j ∈ s, r j • v j = 0 := by
      funext x
      apply hφ
      have hx := congrFun ha (F x)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hF] at hx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_zero,
        map_sum, map_mul, hr']
      exact hx
    have hdiff : ∑ j ∈ s.erase i, (r j - a j) • v j = 0 := by
      rw [Finset.sum_erase_eq_sub hi, hri, hai, sub_self, zero_smul, sub_zero]
      simp only [sub_smul, Finset.sum_sub_distrib, hroot, ha, sub_self]
    have hfixed (j) (hj : j ∈ s) : φ (a j) = a j := by
      by_cases he : j = i
      · rw [he, hai, map_one]
      have heq := ih (s.erase i) (Finset.erase_ssubset hi) (fun k => r k - a k)
        hdiff j (Finset.mem_erase.mpr ⟨he, hj⟩)
      exact (congrArg φ (sub_eq_zero.mp heq)).symm.trans (hr' j)
    have hex (j) : ∃ b : K, j ∈ s → algebraMap K L b = a j := by
      by_cases hj : j ∈ s
      · obtain ⟨b, hb⟩ := frobenius_fixed (K := K) (hfixed j hj)
        exact ⟨b, fun _ => hb⟩
      exact ⟨0, fun h => False.elim (hj h)⟩
    choose b hb using hex
    have hrel : ∑ j ∈ s, b j • v j = 0 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) ha
      intro j hj
      rw [← hb j hj, IsScalarTower.algebraMap_smul]
    have he := hb i hi
    rw [linearIndependent_iff'.mp hv s b hrel i hi, map_zero, hai] at he
    exact zero_ne_one he


theorem ann_rank (h : ∀ x ∈ V, (fun i => (x i) ^ Fintype.card K) ∈ V) :
    Fintype.card σ - finrank K (ann K V) ≤ Set.finrank L V := by
  let E := evaluation K V
  let B := finBasis K E.range
  let b := fun i => (B i).val
  let F : V → V := fun x => ⟨fun i => (x.val i) ^ Fintype.card K, h x x.property⟩
  have hb : LinearIndependent K b :=
    B.linearIndependent.map' E.range.subtype E.range.ker_subtype
  have heq (i) (x : V) : b i (F x) = FiniteField.frobeniusAlgHom K L (b i x) := by
    obtain ⟨a, ha⟩ := (B i).property
    unfold b
    rw [← ha]
    unfold E
    rw [evaluation_apply, evaluation_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, AlgHom.commutes]
    rfl
  have hl := independent_of_frobenius hb F heq
  let W := Submodule.span L V
  let R : Dual L W →ₗ[L] (V → L) :=
    LinearMap.pi fun x : V => Dual.eval L W ⟨x.val, Submodule.subset_span x.property⟩
  have hmem (i) : b i ∈ R.range := by
    obtain ⟨a, ha⟩ := (B i).property
    let u (j : σ) : Dual L W := (LinearMap.proj j).comp W.subtype
    refine ⟨∑ j, algebraMap K L (a j) • u j, ?_⟩
    unfold b
    rw [← ha]
    funext x
    change (∑ j, algebraMap K L (a j) • u j) ⟨x.val, Submodule.subset_span x.property⟩ =
      evaluation K V a x
    rw [evaluation_apply, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  have hli : LinearIndependent L (fun i => (⟨b i, hmem i⟩ : R.range)) :=
    LinearIndependent.of_comp R.range.subtype hl
  have hd := hli.fintype_card_le_finrank.trans R.finrank_range_le
  rw [Fintype.card_fin, Subspace.dual_finrank_eq] at hd
  have hr := E.finrank_range_add_finrank_ker
  rw [finrank_pi] at hr
  change Fintype.card σ - finrank K E.ker ≤ finrank L W
  omega

end Thresholds.Geo
end
