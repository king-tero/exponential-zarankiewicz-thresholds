import Thresholds.BezoutDefs
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Option
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Bezout
open MvPolynomial

/-- Store the difference between the degree bound and the actual degree at `none`. -/
private def addSlack (σ : Type*) [Fintype σ] (t : ℕ) :
    {f : σ → ℕ // ∑ i, f i ≤ t} ≃ {g : Option σ → ℕ // ∑ i, g i = t} where
  toFun f := ⟨fun i => i.elim (t - ∑ j, f.val j) f.val, by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel f.property⟩
  invFun g := ⟨fun i => g.val (some i), by
    have h := g.property
    rw [Fintype.sum_option] at h
    exact (Nat.le_add_left _ _).trans h.le⟩
  left_inv _ := rfl
  right_inv g := by
    apply Subtype.ext
    funext i
    cases i with
    | some j => rfl
    | none =>
      have h := g.property
      rw [Fintype.sum_option] at h
      change t - (∑ i, g.val (some i)) = g.val none
      exact (Nat.sub_eq_iff_eq_add ((Nat.le_add_left _ _).trans h.le)).mpr h.symm

/-- Monomials of degree at most `t` correspond to multisets of size `t`
on the variables and one additional symbol. -/
theorem count_piece (K σ : Type*) [Field K] [Fintype σ] (t : ℕ) :
    Module.finrank K (restrictTotalDegree σ K t) =
      (t + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  let S := {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ t}
  let e : S ≃ {f : σ → ℕ // ∑ i, f i ≤ t} :=
    Finsupp.equivFunOnFinite.subtypeEquiv (by simp [S, Finsupp.sum_fintype])
  let indices := e.trans ((addSlack σ t).trans (Sym.equivNatSumOfFintype (Option σ) t).symm)
  rw [restrictTotalDegree, Module.finrank_eq_card_basis ((basisRestrictSupport K S).reindex indices),
    Sym.card_sym_eq_choose, Fintype.card_option, Nat.add_comm (Fintype.card σ + 1),
    ← Nat.add_assoc, Nat.add_sub_cancel, Nat.choose_symm_add]

end Thresholds.Bezout

