import Thresholds.SidedDefs

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Sided

open MvPolynomial Thresholds.Geo Thresholds.Clean

variable {K : Type*} [Field K] {s m w T : ℕ}

/-- Restrict to the prescribed rows and translate each row. All unused rows
form a free factor of the sample space. -/
private theorem prob_rows {E F : Type*} [AddGroup E] [Finite E] (r : Fin s ↪ Fin m)
    (b : Fin s → E) (S : Set ((Fin s → E) × F)) :
    prob {z : (Fin m → E) × F | ((fun i => z.1 (r i) - b i), z.2) ∈ S} = prob S := by
  classical
  let J := ↥(Set.range r)ᶜ
  let e : Fin s ⊕ J ≃ Fin m :=
    (Equiv.sumCongr (Equiv.ofInjective r r.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl _)
  let f : (Fin m → E) ≃ (Fin s → E) × (J → E) :=
    (Equiv.arrowCongr e.symm (Equiv.refl E)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let g : (Fin m → E) × F ≃ ((Fin s → E) × F) × (J → E) :=
    (Equiv.prodCongr f (Equiv.refl F)).trans <|
      (Equiv.prodAssoc _ _ _).trans <|
      (Equiv.prodCongr (Equiv.subRight b) (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm
  change prob (g ⁻¹' (Prod.fst ⁻¹' S)) = prob S
  rw [prob_equiv, ← Set.prod_univ, prob, Set.ncard_prod, Set.ncard_univ, Nat.card_prod,
    Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

private def constantRow (s w : ℕ) (a : K) : MainEq K s 0 w := by
  have h1 : (1 : Poly K (0+w) s) ∈ allAffine K (0+w) s :=
    Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert _ _))
  have h2 := (allAffine K (0+w) s).smul_mem a h1
  refine ⟨C a, Submodule.mem_sup_left (Submodule.mem_sup_left ?_)⟩
  rw [pow_two]
  simpa only [smul_eq_C_mul, mul_one] using Submodule.mul_mem_mul h2 h1

private theorem translated_solutions (x : Fin m → MainEq K s 0 w) (t : Terms K s 0 w T)
    (r : Fin s ↪ Fin m) (a : Fin s → K) :
    {y | y ∈ columns t ∧ ∀ i, polyEval K (0+w) s (x (r i)).val y = a i} =
      solutions (Fin.elim0 : Fin 0 → Aux K s 0 w)
        (fun i => x (r i) - constantRow s w (a i)) t := by
  ext y
  simp [solutions, columns, constantRow, polyEval_apply, sub_eq_zero, and_comm]

theorem bad_bound [Fintype K] (hq : 5 ≤ Fintype.card K) (hs : 2 ≤ s) (hT : 2*s^2 ≤ T)
    (hw : w = Geo.extra s T 0) (r : Fin s ↪ Fin m) (a : Fin s → K) :
    prob (bad (w := w) (T := T) (2^(s+w) * degreeProduct T w) r a) ≤
      Geo.failure (Fintype.card K) (s+w) w T := by
  let c : Fin 0 → Aux K s 0 w := Fin.elim0
  have hc : goodCone (AlgebraicClosure K) s c := by
    intro p _
    simpa using dim_le p
  have h := excess_probability (T := T) (AlgebraicClosure K) hq
    (show 0+s = s+0 by omega) hc hs (by omega) hT hw
  rw [← prob_rows r (fun i => constantRow s w (a i))] at h
  refine (prob_mono ?_).trans h
  rintro ⟨x, t⟩ hx
  change 2^(s+w) * degreeProduct T w <
    {y | y ∈ columns t ∧ ∀ i, polyEval K (0+w) s (x (r i)).val y = a i}.ncard at hx
  rw [translated_solutions] at hx
  change width s 0 0 w T < ((solutions c (fun i => x (r i) - constantRow s w (a i)) t).ncard : ℝ)
  simp only [width, pow_zero, mul_one, Nat.add_zero]
  exact_mod_cast hx

end Thresholds.Sided
end
