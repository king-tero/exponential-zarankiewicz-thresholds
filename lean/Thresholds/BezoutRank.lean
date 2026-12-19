import Thresholds.BezoutDefs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Dimension inequalities for the degree filtration of an affine coordinate ring. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Bezout

open Module MvPolynomial LinearMap

variable {K σ : Type*} [Field K] {I J p : Ideal (MvPolynomial σ K)}

/-- Projection from the quotient by I maps the filtered piece onto the
piece of the same degree in the quotient by J. -/
private theorem piece_projection (h : I ≤ J) (t : ℕ) :
    ((Ideal.Quotient.factorₐ K h).toLinearMap.domRestrict (piece I t)).range = piece J t := by
  rw [range_domRestrict, piece, piece, ← Submodule.map_comp]
  rfl

variable [Fintype σ]

instance piece_finiteDimensional (I : Ideal (MvPolynomial σ K)) (t : ℕ) :
    FiniteDimensional K (piece I t) := by
  unfold piece
  infer_instance

theorem rank_le (I : Ideal (MvPolynomial σ K)) (t : ℕ) :
    H I t ≤ finrank K (restrictTotalDegree σ K t) :=
  Submodule.finrank_map_le (Ideal.Quotient.mkₐ K I).toLinearMap _

theorem rank_mono (I : Ideal (MvPolynomial σ K)) : Monotone (H I) := by
  intro s t hst
  apply Submodule.finrank_mono
  apply Submodule.map_mono
  intro f hf
  exact (mem_restrictTotalDegree σ t f).mpr (((mem_restrictTotalDegree σ s f).mp hf).trans hst)

theorem rank_anti (h : I ≤ J) (t : ℕ) : H J t ≤ H I t := by
  unfold H
  rw [← piece_projection h t]
  exact finrank_range_le _

/-- Multiples of b in degree at most t + d die modulo J. Their dimension
modulo I is at least the dimension in degree t modulo p, by the kernel hypothesis. -/
theorem rank_step {b : MvPolynomial σ K} {d : ℕ} (hIJ : I ≤ J) (hb : b ∈ J)
    (hd : b.totalDegree ≤ d) (hker : ∀ f, b * f ∈ I → f ∈ p) (t : ℕ) :
    H J (t + d) + H p t ≤ H I (t + d) := by
  let π := (Ideal.Quotient.factorₐ K hIJ).toLinearMap.domRestrict (piece I (t + d))
  let T : restrictTotalDegree σ K t →ₗ[K] piece I (t + d) :=
    ((Ideal.Quotient.mkₐ K I).toLinearMap.comp (LinearMap.mulLeft K b)).restrict (by
      intro f hf
      refine ⟨b * f, (mem_restrictTotalDegree σ _ _).mpr ?_, rfl⟩
      have ht := (mem_restrictTotalDegree σ t f).mp hf
      exact (totalDegree_mul b f).trans ((Nat.add_le_add hd ht).trans_eq (Nat.add_comm d t)))
  let P := (Ideal.Quotient.mkₐ K p).toLinearMap.domRestrict (restrictTotalDegree σ K t)
  have hr : range T ≤ ker π := by
    rintro _ ⟨f, rfl⟩
    change Ideal.Quotient.mk J (b * f.val) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right _ hb)
  have hk : ker T ≤ ker P := by
    intro f hf
    have hz : Ideal.Quotient.mk I (b * f.val) = 0 := congrArg Subtype.val (mem_ker.mp hf)
    change Ideal.Quotient.mk p f.val = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker _ (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  have hπ := π.finrank_range_add_finrank_ker
  have hP := P.finrank_range_add_finrank_ker
  have hT := T.finrank_range_add_finrank_ker
  have h₁ := Submodule.finrank_mono hr
  have h₂ := Submodule.finrank_mono hk
  rw [show range π = piece J (t + d) from piece_projection hIJ _] at hπ
  rw [show range P = piece p t from range_domRestrict _ _] at hP
  unfold H
  omega

end Thresholds.Bezout
