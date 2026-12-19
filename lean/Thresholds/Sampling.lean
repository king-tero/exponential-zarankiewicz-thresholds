import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds

open Module

private theorem sample_partition {α β : Type*} [Finite α] [Finite β] (f : α → β)
    {m n : ℕ} (h : ∀ b, Nat.card {a // f a = b} * m ≤ n) :
    Nat.card α * m ≤ Nat.card β * n := by
  let := Fintype.ofFinite β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Finset.sum_mul]
  exact (Finset.sum_le_sum (fun b _ => h b)).trans_eq (by simp [Nat.card_eq_fintype_card])

variable {K U V : Type*} [Field K] [Fintype K] [AddCommGroup U] [Module K U]
  [FiniteDimensional K U] [AddCommGroup V] [Module K V] {p d : ℕ}

/-- Record a basis of the d relations among the left samples by an injection
A from K^d to K^p. There are at most q^(dp) choices. For each fixed A, the map
X ↦ BXA onto maps from K^d to the image of B has rank at least 2dp. -/
private theorem left_sample_count (B : U →ₗ[K] V) (hr : 2 * p ≤ finrank K B.range) (d : ℕ) :
    Nat.card {X : (Fin p → K) →ₗ[K] U // finrank K (B.comp X).ker = d} *
      Nat.card K ^ (d * p) ≤ Nat.card (Fin p → U) := by
  let P := Fin p → K
  let D := Fin d → K
  let S := {X : P →ₗ[K] U // finrank K (B.comp X).ker = d}
  let I := {A : D →ₗ[K] P // Function.Injective A}
  have : Finite (P →ₗ[K] U) := Module.finite_of_finite K
  have : Finite (D →ₗ[K] P) := Module.finite_of_finite K
  have hI : Nat.card I ≤ Nat.card K ^ (d * p) := by
    have h := Nat.card_le_card_of_injective (fun a : I => a.val) Subtype.val_injective
    rw [Module.natCard_eq_pow_finrank (K := K) (V := D →ₗ[K] P), finrank_linearMap] at h
    simpa [P, D, finrank_pi] using h
  have hw (X : S) : ∃ A : I, ∀ z : D, B (X.val (A.val z)) = 0 := by
    let L := (B.comp X.val).ker
    let e : D ≃ₗ[K] L := LinearEquiv.ofFinrankEq D L (by
      simpa [D, L, finrank_pi] using X.property.symm)
    refine ⟨⟨L.subtype.comp e.toLinearMap, L.subtype_injective.comp e.injective⟩, ?_⟩
    intro z
    exact (e z).property
  choose A hA using hw
  have hcount : Nat.card S * Nat.card K ^ (d * (2 * p)) ≤ Nat.card I * Nat.card (P →ₗ[K] U) := by
    apply sample_partition A
    intro a
    let T : (P →ₗ[K] U) →ₗ[K] (D →ₗ[K] B.range) :=
      (B.rangeRestrict.compRight K).comp (a.val.lcomp K U)
    have hsur : Function.Surjective T := by
      obtain ⟨i, hi⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
      obtain ⟨r, hred⟩ :=
        a.val.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr a.property)
      intro Y
      refine ⟨i.comp (Y.comp r), LinearMap.ext fun z => ?_⟩
      change B.rangeRestrict (i (Y (r (a.val z)))) = Y z
      rw [show r (a.val z) = z from LinearMap.congr_fun hred z]
      exact LinearMap.congr_fun hi (Y z)
    have hker (X : {X : S // A X = a}) : X.val.val ∈ T.ker := by
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      change B (X.val.val (a.val z)) = 0
      simpa only [X.property] using hA X.val z
    let g (X : {X : S // A X = a}) : T.ker := ⟨X.val.val, hker X⟩
    have hg : Function.Injective g := by
      intro X Y h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : T.ker => z.val) h))
    have hdim := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, finrank_linearMap K K D,
      show finrank K D = d by simp [D]] at hdim
    apply (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective g hg)).trans
    rw [Module.natCard_eq_pow_finrank (K := K) (V := T.ker),
      Module.natCard_eq_pow_finrank (K := K) (V := P →ₗ[K] U), ← pow_add]
    apply Nat.pow_le_pow_right Nat.card_pos
    rw [add_comm, ← hdim]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left d hr) _
  have he : Nat.card (P →ₗ[K] U) = Nat.card (Fin p → U) :=
    Nat.card_congr ((Pi.basisFun K (Fin p)).constr K).toEquiv.symm
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := d * p) (Nat.card_pos (α := K)))
  rw [mul_assoc, ← pow_add, show d * p + d * p = d * (2 * p) by ring]
  apply hcount.trans
  rw [he, mul_comm (Nat.card I)]
  exact Nat.mul_le_mul_left _ hI

variable [FiniteDimensional K V]

/-- With the first tuple fixed, each vector of the second tuple must belong
to the annihilator of the image of the first tuple. -/
private theorem right_sample_count {α : Type*} (Y : α → Fin p → V) (hy : Function.Injective Y)
    (L : (Fin p → K) →ₗ[K] Dual K V) (hd : finrank K L.ker = d)
    (h : ∀ z i j, L (Pi.basisFun K (Fin p) i) (Y z j) = 0) :
    Nat.card α * Nat.card K ^ ((p - d) * p) ≤ Nat.card (Fin p → V) := by
  let W := L.range.dualCoannihilator
  have : Finite V := Module.finite_of_finite K
  have hmem (z : α) (j : Fin p) : Y z j ∈ W := by
    have hzero : L.flip (Y z j) = 0 := by
      apply (Pi.basisFun K (Fin p)).ext
      exact fun i => h z i j
    apply (Submodule.mem_dualCoannihilator _).mpr
    rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun hzero x
  let g (z : α) (j : Fin p) : W := ⟨Y z j, hmem z j⟩
  have hg : Function.Injective g := by
    intro a b he
    exact hy (funext fun j => congrArg (fun w : W => w.val) (congrFun he j))
  have hdim : finrank K W + (p - d) = finrank K V := by
    have hr := L.finrank_range_add_finrank_ker
    rw [finrank_pi, Fintype.card_fin, hd] at hr
    have ha := Subspace.finrank_add_finrank_dualCoannihilator_eq L.range
    change finrank K L.range + finrank K W = finrank K V at ha
    omega
  apply (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective g hg)).trans_eq
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := K) (V := W),
    Module.natCard_eq_pow_finrank (K := K) (V := V), ← pow_mul, ← pow_add, ← Nat.add_mul,
    hdim, pow_mul]

/-- The sampling estimate of Lemma 8. Partition by the nullity d of B on the
left sample. The left and right counts save dp and (p - d)p powers of q. -/
theorem sampling_count [Fintype U] [Fintype V] [DecidableEq K]
    (B : U →ₗ[K] Dual K V) (hr : 2 * p ≤ finrank K B.range) :
    Fintype.card {xy : (Fin p → U) × (Fin p → V) // ∀ i j, B (xy.1 i) (xy.2 j) = 0} *
      Fintype.card K ^ (p ^ 2) ≤ (p + 1) * Fintype.card ((Fin p → U) × (Fin p → V)) := by
  let P := Fin p → K
  let b := Pi.basisFun K (Fin p)
  let e : (Fin p → U) ≃ₗ[K] (P →ₗ[K] U) := b.constr K
  let Ω := {xy : (Fin p → U) × (Fin p → V) // ∀ i j, B (xy.1 i) (xy.2 j) = 0}
  let n (z : Ω) : Fin (p + 1) := ⟨finrank K (B.comp (e z.val.1)).ker, by
    have h := (B.comp (e z.val.1)).finrank_range_add_finrank_ker
    rw [show finrank K P = p by simp [P]] at h
    omega⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_fin (p + 1), Nat.card_prod]
  apply sample_partition n
  intro d
  let H := {z : Ω // n z = d}
  let S := {X : P →ₗ[K] U // finrank K (B.comp X).ker = d.val}
  have : Finite (P →ₗ[K] U) := Module.finite_of_finite K
  let f (z : H) : S := ⟨e z.val.val.1, congrArg Fin.val z.property⟩
  have hright : Nat.card H * Nat.card K ^ ((p - d.val) * p) ≤
      Nat.card S * Nat.card (Fin p → V) := by
    apply sample_partition f
    intro X
    let Z := {z : H // f z = X}
    let Y (z : Z) := z.val.val.val.2
    have hx (z : Z) : e z.val.val.val.1 = X.val :=
      congrArg (fun t : S => t.val) z.property
    have hy : Function.Injective Y := by
      intro z z' he
      refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext ?_ he)))
      exact e.injective ((hx z).trans (hx z').symm)
    apply right_sample_count Y hy (B.comp X.val) X.property
    intro z i j
    have hxi : X.val (b i) = z.val.val.val.1 i :=
      (LinearMap.congr_fun (hx z).symm (b i)).trans (b.constr_basis K _ i)
    change B (X.val (b i)) (Y z j) = 0
    rw [hxi]
    exact z.val.val.property i j
  have hleft : Nat.card S * Nat.card K ^ (d.val * p) ≤ Nat.card (Fin p → U) :=
    left_sample_count B hr d.val
  have hpow : p ^ 2 = (p - d.val) * p + d.val * p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), pow_two]
  rw [hpow, pow_add, ← mul_assoc]
  apply (Nat.mul_le_mul_right _ hright).trans
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ hleft

end Thresholds
