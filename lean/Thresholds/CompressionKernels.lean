import Thresholds.CompressionPencil
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.Operations

/-! Extract the two small-codimension spaces in Lemma 8 by duality. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds

open Module LinearMap

noncomputable section

variable {K E : Type*} [Field K] [CommRing E] [Algebra K E]

/-- Testing a product against an arbitrary linear functional. On `Fin l → K` these
are precisely the weighted coordinate products of Lemma 8. -/
def compressionForm (U V : Submodule K E) (φ : Dual K E) : U →ₗ[K] Dual K V :=
  LinearMap.mk₂ K (fun x y ↦ φ ((x : E) * (y : E)))
    (by intros; simp [add_mul]) (by intros; simp)
    (by intros; simp [mul_add]) (by intros; simp)

private theorem compressionForm_flip (U : Submodule K E) (φ : Dual K E) :
    (compressionForm U U φ).flip = compressionForm U U φ := by
  ext x y
  exact congrArg φ (mul_comm (y : E) (x : E))

variable [Fintype K] [FiniteDimensional K E]

/-- If every functional killing N induces a low-rank form, one maximal-rank
functional gives both kernels, with the same kernel on equal factors. -/
theorem compression_kernels {p : ℕ} (U V N : Submodule K E)
    (hq : finrank K E < Fintype.card K ∨ 2 * p ≤ Fintype.card K)
    (hr : ∀ φ ∈ N.dualAnnihilator, finrank K (range (compressionForm U V φ)) < 2 * p) :
    ∃ U₀ V₀ : Submodule K E, U₀ ≤ U ∧ V₀ ≤ V ∧ U₀ * V₀ ≤ N ∧
      finrank K U - finrank K U₀ ≤ 2 * p - 1 ∧ finrank K V - finrank K V₀ ≤ 2 * p - 1 ∧
      (U = V → U₀ = V₀) := by
  let : Finite (Dual K E) := Module.finite_of_finite K
  obtain ⟨φ, hmax⟩ := Finite.exists_max
    (fun ψ : N.dualAnnihilator ↦ finrank K (range (compressionForm U V ψ)))
  let A := compressionForm U V φ
  have hA : finrank K (range A) < 2 * p := hr φ φ.property
  refine ⟨(ker A).map U.subtype, (ker A.flip).map V.subtype,
    U.map_subtype_le _, V.map_subtype_le _, Submodule.mul_le.mpr ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff N _).mp
    intro ψ hψ
    have hpencil (t : K) : finrank K (range (compressionForm U V ψ - t • A)) ≤
        finrank K (range A) := by
      have hform : compressionForm U V ψ - t • A = compressionForm U V (ψ - t • φ.val) := by
        ext u v
        rfl
      rw [hform]
      exact hmax ⟨_, N.dualAnnihilator.sub_mem hψ (N.dualAnnihilator.smul_mem t φ.property)⟩
    have hq' : finrank K (range A) < Fintype.card K :=
      hq.elim (A.finrank_range_le.trans U.finrank_le).trans_lt hA.trans_le
    obtain ⟨u, hu⟩ := compression_pencil A (compressionForm U V ψ) hpencil hq'
      (x := x) (mem_ker.mp hx)
    change compressionForm U V ψ x y = 0
    rw [← hu]
    exact LinearMap.congr_fun (mem_ker.mp hy) u
  · rw [Submodule.finrank_map_subtype_eq]
    have h := A.finrank_range_add_finrank_ker
    omega
  · rw [Submodule.finrank_map_subtype_eq, ← dualCoannihilator_range_eq_ker_flip]
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (range A)
    omega
  · intro heq
    unfold A
    subst V
    rw [compressionForm_flip]

end

end Thresholds
