import Thresholds.Systems

/-! Component counts and the remaining dimension along prefixes of the affine system. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo

open MvPolynomial Thresholds.Clean

variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L]
    {B R P N w T i : ℕ}

private def equations (c : Fin P → Aux K B R w) (x : Fin N → MainEq K B R w)
    (y : (j : Fin i) → TermEq K B R w T j) :
    (Fin P ⊕ Fin N) ⊕ Fin i → Poly L (R+w) B :=
  Sum.elim (Sum.elim (fun j => map (algebraMap K L) (c j).val)
    (fun j => mainPoly L j (x j))) (fun j => termPoly L j (y j))

private theorem equations_span (c : Fin P → Aux K B R w) (x : Fin N → MainEq K B R w)
    (y : (j : Fin i) → TermEq K B R w T j) :
    Ideal.span (Set.range (equations L c x y)) =
      stage (stage (initial L c) (mainPoly L) x) (termPoly (T := T) L) y := by
  simp only [equations, Set.Sum.elim_range, Ideal.span_union, initial, stage]

private theorem map_degree {σ : Type*} (f : MvPolynomial σ K) :
    (map (algebraMap K L) f).totalDegree = f.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective _ (algebraMap K L).injective]

private theorem prefix_product (T : ℕ) (hi : i ≤ w) :
    (∏ j : Fin i, terminalDegree T (w-j.val)) ≤ degreeProduct T w := by
  rw [degreeProduct, ← prod_terminal_reverse,
    Fin.prod_univ_eq_prod_range (fun j => terminalDegree T (w-j)) i,
    Fin.prod_univ_eq_prod_range (fun j => terminalDegree T (w-j)) w]
  refine Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hi) ?_
  intro j hj _
  exact le_trans (by decide : 1 ≤ 4)
    (terminalDegree_spec T (Nat.sub_pos_of_lt (Finset.mem_range.mp hj))).1

variable [IsAlgClosed L]

private theorem prefix_count (c : Fin P → Aux K B R w) (x : Fin N → MainEq K B R w)
    (y : (j : Fin i) → TermEq K B R w T j) (hN : P + N ≤ B + R) (hi : i ≤ w) :
    ((stage (stage (initial L c) (mainPoly L) x)
      (termPoly (T := T) L) y).minimalPrimes.ncard : ℝ) ≤ 4^(B+R+w) * degreeProduct T w := by
  let d : (Fin P ⊕ Fin N) ⊕ Fin i → ℕ :=
    Sum.elim (fun _ => 4) (fun j => terminalDegree T (w-j.val))
  have hd : ∀ j, 1 ≤ d j := by
    rintro (j | j)
    · exact (by decide : 1 ≤ 4)
    exact le_trans (by decide : 1 ≤ 4) (terminalDegree_spec T (show 0 < w-j.val by omega)).1
  have hf : ∀ j, (equations L c x y j).totalDegree ≤ d j := by
    rintro ((j | j) | j) <;>
      simp only [equations, d, Sum.elim_inl, Sum.elim_inr, mainPoly, termPoly, map_degree]
    · exact (totalDegree_C (c j).property).trans (by decide)
    · exact totalDegree_H (x j).property
    · exact (mem_restrictTotalDegree _ _ _).mp (y j).property
  have h := Bezout.bezout_components (equations L c x y) d hd hf
  rw [equations_span, Fintype.prod_sum_type] at h
  simp only [d, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin] at h
  exact_mod_cast h.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 4) (show P + N ≤ B + R + w by omega))
    (prefix_product T hi))

theorem main_count (c : Fin P → Aux K B R w) (T : ℕ) (hN : P + N = B + R) :
    ∀ i < N, ∀ y : Fin i → MainEq K B R w,
      ((stage (initial L c) (mainPoly L) y).minimalPrimes.ncard : ℝ) ≤
        4^(B+R+w) * degreeProduct T w := by
  intro i hi y
  simpa [stage] using prefix_count L c y (T := T) (i := 0)
    (fun j => Fin.elim0 j) (by omega) (Nat.zero_le w)

theorem term_count (c : Fin P → Aux K B R w) (x : Fin N → MainEq K B R w)
    (T : ℕ) (hN : P + N = B + R) :
    ∀ i < w, ∀ y : (j : Fin i) → TermEq K B R w T j,
      ((stage (stage (initial L c) (mainPoly L) x)
        (termPoly (T := T) L) y).minimalPrimes.ncard : ℝ) ≤ 4^(B+R+w) * degreeProduct T w :=
  fun _ hi y => prefix_count L c x y hN.le hi.le

theorem term_dim (c : Fin P → Aux K B R w) (x : Fin N → MainEq K B R w)
    (T : ℕ) (hN : P + N = B + R) :
    ∀ i < w, ∀ y : (j : Fin i) → TermEq K B R w T j,
      ∀ p ∈ (stage (stage (initial L c) (mainPoly L) x)
        (termPoly (T := T) L) y).minimalPrimes, w-i ≤ dim p := by
  classical
  intro i _ y p hp
  have hg : Bezout.generated (stage (stage (initial L c) (mainPoly L) x)
      (termPoly (T := T) L) y) (P + N + i) := by
    refine ⟨Finset.univ.image (equations L c x y), Finset.card_image_le.trans ?_, ?_⟩
    · simp
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, equations_span]
  obtain ⟨_, hc⟩ := Bezout.min_coords hg hp
  have h := le_dim hc
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

end Thresholds.Geo
