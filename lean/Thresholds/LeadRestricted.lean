import Thresholds.LeadCoords

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo

open MvPolynomial Thresholds.Clean Module

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {B R : ℕ}

def yForm (L : Type*) [Field L] [Algebra K L] (R : ℕ) (a : Fin B → K) : Poly L R B :=
  ∑ i, C (algebraMap K L (a i)) * X (.inr i)

def yIdeal (L : Type*) [Field L] [Algebra K L] (R : ℕ) (U : Submodule K (Fin B → K)) :
    Ideal (Poly L R B) :=
  Ideal.span (yForm (K := K) L R '' (U : Set (Fin B → K)))

theorem yForm_degree (a : Fin B → K) : (yForm L R a).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

variable {p : Ideal (Poly L R B)} {U : Submodule K (Fin B → K)}

private theorem sum_eq_zero (h : yIdeal L R U ≤ p) (a : U) :
    ∑ i, algebraMap K L (a.val i) • Ideal.Quotient.mk p (X (.inr i)) = 0 := by
  have ha : yForm L R a.val ∈ p := h (Ideal.subset_span ⟨a.val, a.property, rfl⟩)
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  change Ideal.Quotient.mkₐ L p (yForm L R a.val) = 0 at hz
  simp only [yForm, ← smul_eq_C_mul, map_sum, map_smul] at hz
  exact hz

/-- Restricting to the complementary coordinates is injective on the space of
relations, since the selected coordinate classes are linearly independent over L. -/
theorem indep_yIdeal {u : ℕ} (h : yIdeal L R U ≤ p) (hi : indepOn p Sum.inr u) :
    u + finrank K U ≤ B := by
  classical
  obtain ⟨c, hc⟩ := hi
  have hinj : Function.Injective c := by
    intro i j hij
    exact hc.injective (by rw [hij])
  let f : U →ₗ[K] (↥(Set.range c)ᶜ → K) :=
    (LinearMap.funLeft K K Subtype.val).comp U.subtype
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    have hzero (i : Fin B) (hi : i ∉ Set.range c) : a.val i = 0 :=
      congrFun ha ⟨i, hi⟩
    have hsum : ∑ j, algebraMap K L (a.val (c j)) • Ideal.Quotient.mk p (X (.inr (c j))) = 0 := by
      refine Eq.trans ?_ (sum_eq_zero h a)
      exact Fintype.sum_of_injective c hinj _ _ (fun i hi => by simp [hzero i hi]) (fun _ => rfl)
    have hcoeff := Fintype.linearIndependent_iff.mp hc.linearIndependent
      (fun i => algebraMap K L (a.val (c i))) hsum
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi
      change a.val (c j) = 0
      apply (algebraMap K L).injective
      rw [map_zero]
      exact hcoeff j
    exact hzero i hi
  have hrank := LinearMap.finrank_le_finrank_of_injective hf
  rw [finrank_pi, Fintype.card_compl_set, ← Fintype.card_congr (Equiv.ofInjective c hinj),
    Fintype.card_fin, Fintype.card_fin] at hrank
  have hcard := Fintype.card_le_of_injective c hinj
  rw [Fintype.card_fin, Fintype.card_fin] at hcard
  omega

theorem dim_yIdeal (hp : p.IsPrime) (h : yIdeal L R U ≤ p) : dim p + finrank K U ≤ B + R := by
  obtain ⟨r, b, hdim, hr, _, _, hb⟩ := block_sizes hp
  have hcut := indep_yIdeal h hb
  omega

end Thresholds.Geo
end
