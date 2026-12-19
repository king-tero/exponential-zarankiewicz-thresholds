import Thresholds.Experiment

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Clean

open Module

variable {K A ι : Type*} [Field K] {l D : ℕ}

private def restrictTuple (U : Functions K A) (t : Fin l → A) : U →ₗ[K] (Fin l → K) :=
  (pull K t).toLinearMap.domRestrict U

private def holdsEquiv (E : ι → Functions K A) (t : Fin l → A) :
    ↥(holds (locus E) t) ≃ (∀ i, ↥(LinearMap.ker (restrictTuple (E i) t))) where
  toFun ω i := ⟨ω.val i, LinearMap.mem_ker.mpr (funext fun j => ω.property j i)⟩
  invFun f := ⟨fun i => (f i).val, fun j i => congrFun (LinearMap.mem_ker.mp (f i).property) j⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype K] [Fintype A]

private theorem kernel_prob (U : Functions K A) (t : Fin l → A) :
    (Nat.card (LinearMap.ker (restrictTuple U t)) : ℝ) / Nat.card U =
      (Fintype.card K : ℝ) ^ (-(finrank K (rows U t) : ℝ)) := by
  have hr := (restrictTuple U t).finrank_range_add_finrank_ker
  have he : LinearMap.range (restrictTuple U t) = rows U t :=
    LinearMap.range_domRestrict U _
  rw [he] at hr
  have hq : (0 : ℝ) < Fintype.card K := by positivity
  rw [Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker (restrictTuple U t)),
    Module.natCard_eq_pow_finrank (K := K) (V := U), Nat.card_eq_fintype_card,
    Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_sub hq, ← hr, Nat.cast_add]
  congr 1
  ring

theorem prob_locus [Fintype ι] (E : ι → Functions K A) (t : Fin l → A) :
    prob (holds (locus E) t) =
      (Fintype.card K : ℝ) ^ (-(∑ i, (finrank K (rows (E i) t) : ℝ))) := by
  rw [prob, ← Nat.card_coe_set_eq, Nat.card_congr (holdsEquiv E t)]
  unfold Draw
  rw [Nat.card_pi, Nat.card_pi, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib,
    Real.rpow_neg (by positivity), Real.rpow_sum_of_nonneg (by positivity) (by intros; positivity),
    ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [kernel_prob, Real.rpow_neg (by positivity)]


variable {H C : Functions K A} {G : Fin D → Functions K A}

private theorem prob_points (P : ℕ) (C : Functions K A) (G : Fin D → Functions K A)
    (t : Fin l → A) :
    prob (holds (points P C G) t) = (Fintype.card K : ℝ) ^
      (- ((P : ℝ) * finrank K (rows C t) + ∑ i, (finrank K (rows (G i) t) : ℝ))) := by
  rw [points, prob_locus, Fintype.sum_sum_type]
  change (Fintype.card K : ℝ) ^
    (- ((∑ _ : Fin P, (finrank K (rows C t) : ℝ)) +
      ∑ i, (finrank K (rows (G i) t) : ℝ))) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem tuple_exact (P : ℕ) (hG : ∀ i, H ≤ G i) (t : Fin l → A)
    (hH : rows H t = ⊤) (hC : rows C t = ⊤) :
    prob (holds (points P C G) t) = (Fintype.card K : ℝ) ^ (- (((P : ℝ) + D) * l)) := by
  have hg (i : Fin D) : rows (G i) t = ⊤ := by
    apply top_unique
    rw [← hH]
    exact Submodule.map_mono (hG i)
  rw [prob_points]
  have hr (U : Functions K A) (hu : rows U t = ⊤) : finrank K (rows U t) = l := by
    rw [hu, finrank_top, finrank_pi, Fintype.card_fin]
  have he (i : Fin D) : finrank K (rows (G i) t) = l := hr _ (hg i)
  simp only [he, hr _ hC, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, add_mul]

theorem tuple_bound (P : ℕ) (hG : ∀ i, H ≤ G i) (t : Fin l → A) {δ : ℕ}
    (hH : l ≤ finrank K (rows H t) + 1) (hC : l ≤ finrank K (rows C t) + δ) :
    prob (holds (points P C G) t) ≤ (Fintype.card K : ℝ) ^
      (- ((P : ℝ) + D) * ((l : ℝ) - 1) + P * ((δ : ℝ) - 1)) := by
  rw [prob_points]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fintype.one_lt_card (α := K)).le)
  have hsum : (D : ℝ) * ((l : ℝ) - 1) ≤ ∑ i, (finrank K (rows (G i) t) : ℝ) := by
    calc
      _ = ∑ _ : Fin D, ((l : ℝ) - 1) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        have hm : rows H t ≤ rows (G i) t := Submodule.map_mono (hG i)
        rw [sub_le_iff_le_add]
        exact_mod_cast hH.trans (Nat.add_le_add_right (Submodule.finrank_mono hm) 1)
  have hc : (l : ℝ) - δ ≤ finrank K (rows C t) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast hC
  linarith only [hsum, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) P)]

end Thresholds.Clean
end
