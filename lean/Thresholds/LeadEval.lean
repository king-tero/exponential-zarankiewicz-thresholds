import Thresholds.LeadChance
import Thresholds.LeadCoords
import Thresholds.BezoutCount

/-! Probability bounds for polynomial families containing all low-degree polynomials
in an algebraically independent coordinate block. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo
open Module MvPolynomial

variable {K L σ τ : Type*} [Field K] [Field L] [Algebra K L]
  {u d : ℕ} {p : Ideal (MvPolynomial σ L)} {e : τ → σ}
  {U : Submodule K (MvPolynomial σ K)} [FiniteDimensional K U]

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Extend coefficients of a polynomial family and reduce its values modulo `p`. -/
def modIdeal (p : Ideal (MvPolynomial σ L)) (F : V →ₗ[K] MvPolynomial σ K) :
    V →ₗ[K] (MvPolynomial σ L ⧸ p) :=
  ((Ideal.Quotient.mkₐ K p).comp (mapAlgHom (Algebra.ofId K L))).toLinearMap.comp F

theorem modIdeal_apply (p : Ideal (MvPolynomial σ L)) (F : V →ₗ[K] MvPolynomial σ K)
    (x : V) : modIdeal p F x = Ideal.Quotient.mk p (MvPolynomial.map (algebraMap K L) (F x)) :=
  rfl

variable [FiniteDimensional K V]

theorem prob_of_modIdeal_rank [Fintype K] (p : Ideal (MvPolynomial σ L))
    (F : V →ₗ[K] MvPolynomial σ K) {r : ℕ} (hr : r ≤ finrank K (modIdeal p F).range) :
    Clean.prob {x : V | MvPolynomial.map (algebraMap K L) (F x) ∈ p} ≤
      (Fintype.card K : ℝ) ^ (-(r : ℝ)) := by
  simp only [← Ideal.Quotient.eq_zero_iff_mem]
  refine restriction_lower (L := K) (modIdeal p F) 0 ?_
  rw [Set.finrank, ← LinearMap.coe_range, Submodule.span_eq]
  exact_mod_cast hr

/-- Independent coordinates preserve the rank of any polynomial subspace in them. -/
theorem modIdeal_rank_of_rename {ι : Type*} {c : ι → σ}
    (F : V →ₗ[K] MvPolynomial σ K) (A : Submodule K (MvPolynomial ι K))
    (hc : AlgebraicIndependent L (fun i => Ideal.Quotient.mk p (X (c i))))
    (hA : ∀ f ∈ A, rename c f ∈ F.range) :
    finrank K A ≤ finrank K (modIdeal p F).range := by
  let E := ((Ideal.Quotient.mkₐ K p).comp (mapAlgHom (Algebra.ofId K L))).comp (rename c)
  have hE : Function.Injective E := by
    have he : E = aeval (fun i => Ideal.Quotient.mk p (X (c i))) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]
      change Ideal.Quotient.mk p (MvPolynomial.map (algebraMap K L) (rename c (X i))) = _
      rw [rename_X, map_X]
    rw [he]
    exact algebraicIndependent_iff_injective_aeval.mp (hc.restrictScalars (algebraMap K L).injective)
  let G : A →ₗ[K] (modIdeal p F).range := E.toLinearMap.restrict (by
    intro f hf
    obtain ⟨v, hv⟩ := hA f hf
    refine ⟨v, ?_⟩
    rw [modIdeal_apply, hv]
    rfl)
  apply LinearMap.finrank_le_finrank_of_injective (f := G)
  intro f g h
  exact Subtype.ext (hE (congrArg Subtype.val h))

/-- Each independent monomial of degree at most `d` imposes one constraint over `K`. -/
theorem contains_bound [Fintype K] (hi : indepOn p e u)
    (hu : ∀ (c : Fin u → τ) (f : MvPolynomial (Fin u) K), f.totalDegree ≤ d →
      rename (e ∘ c) f ∈ U) :
    Clean.prob {f : U | MvPolynomial.map (algebraMap K L) f.val ∈ p} ≤
      (Fintype.card K : ℝ) ^ (-(((u + d).choose u : ℕ) : ℝ)) := by
  obtain ⟨c, hc⟩ := hi
  refine prob_of_modIdeal_rank p U.subtype ?_
  have hr := modIdeal_rank_of_rename (p := p) (c := e ∘ c) U.subtype
    (restrictTotalDegree (Fin u) K d) hc (by
      intro f hf
      exact ⟨⟨_, hu c f ((mem_restrictTotalDegree _ _ _).mp hf)⟩, rfl⟩)
  rw [Bezout.count_piece, Fintype.card_fin, Nat.add_comm d u] at hr
  exact hr

end Thresholds.Geo
end
