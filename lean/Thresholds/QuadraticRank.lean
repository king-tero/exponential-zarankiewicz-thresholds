import Thresholds.Jets
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Ring

/-! The quadratic restriction estimate in coordinates adapted to a basis of points
of the union. Missing coordinate products give independent rows at the basis points. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Quad
open MvPolynomial

variable {K ι σ τ : Type*} [Field K] [Fintype σ] [Fintype ι] [Fintype τ]

noncomputable def quad (c : σ → σ → K) : MvPolynomial σ K :=
  ∑ i, ∑ j, C (c i j) * X i * X j

noncomputable def row (c : σ → σ → K) (j : σ) : MvPolynomial σ K :=
  ∑ i, C (c i j + c j i) * X i

/-- Direct expansion along a line without symmetrizing the coefficient matrix. -/
theorem quad_jet (c : σ → σ → K) (x h : σ → K) :
    aeval (line x h) (quad c) =
      Polynomial.C (eval x (quad c)) + Polynomial.X *
      (Polynomial.C (dotProduct (fun i => eval x (row c i)) h) +
        Polynomial.X * Polynomial.C (eval h (quad c))) := by
  have hrow : dotProduct (fun i => eval x (row c i)) h =
      ∑ i, ∑ j, (c i j * x i * h j + c i j * h i * x j) := by
    simp only [dotProduct, row, map_sum, map_mul, eval_C, eval_X,
      Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
  rw [hrow]
  simp only [quad, line, map_sum, map_mul, map_add, eval_C, eval_X, aeval_C, aeval_X,
    Polynomial.algebraMap_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change Polynomial.C (c i j) * _ * _ = _
  ring

/-- Independent first-order rows of quadratics vanishing on a component bound its dimension. -/
theorem quad_rank [Infinite K] {V : Set (σ → K)} (hV : (vanishingIdeal K V).IsPrime)
    (coord : τ → σ)
    (hind : ∀ P : MvPolynomial τ K, (∀ x ∈ V, eval (x ∘ coord) P = 0) → P = 0)
    (c : ι → σ → σ → K)
    (hzero : ∀ x ∈ V, ∀ i, eval x (quad (c i)) = 0)
    {p : σ → K} (hp : p ∈ V)
    (hrank : Function.Surjective (fun h : σ → K => fun i =>
      dotProduct (fun j => eval p (row (c i) j)) h)) :
    Fintype.card τ + Fintype.card ι ≤ Fintype.card σ := by
  let J : Matrix ι σ (MvPolynomial σ K) := Matrix.of (fun i => row (c i))
  refine jet_rank hV coord hind (fun i => quad (c i)) J ?_ hp hrank
  intro x hx h i
  refine ⟨Polynomial.C (dotProduct (fun k => eval x (row (c i) k)) h) +
    Polynomial.X * Polynomial.C (eval h (quad (c i))), ?_, ?_⟩
  · rw [quad_jet, hzero x hx, map_zero, zero_add]
  · simp [J, Matrix.mulVec]

variable {κ : Type*} [DecidableEq σ]

/-- The restriction of a coordinate product to the given set of points. -/
noncomputable def mon (V : Set (σ → K)) (q : σ × σ) : V → K :=
  fun x => x.val q.1 * x.val q.2

private theorem mon_eval (q : σ × σ) (x : σ → K) :
    eval x (quad (fun r t => if q.1 = r ∧ q.2 = t then (1 : K) else 0)) =
    x q.1 * x q.2 := by
  simp [quad, ite_and, ite_mul]

private theorem represent (V : Set (σ → K)) (a : κ → σ × σ) {f : V → K}
    (hf : f ∈ Submodule.span K (Set.range (mon V ∘ a))) :
    ∃ c : σ → σ → K, (∀ r t, (r,t) ∉ Set.range a → c r t = 0) ∧
      ∀ x : V, eval x.val (quad c) = f x := by
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k,rfl⟩ := hy
    refine ⟨fun r t => if (a k).1 = r ∧ (a k).2 = t then 1 else 0, ?_, ?_⟩
    · intro r t h
      exact ite_eq_right (fun he => h ⟨k, Prod.ext he.1 he.2⟩)
    · exact fun x => mon_eval (a k) x.val
  | zero => exact ⟨0, by simp, by simp [quad]⟩
  | add y z _ _ hy hz =>
    obtain ⟨c, hc, hc'⟩ := hy
    obtain ⟨d, hd, hd'⟩ := hz
    refine ⟨fun r t => c r t + d r t, fun r t h => by simp [hc _ _ h, hd _ _ h], ?_⟩
    intro x
    rw [Pi.add_apply, ← hc', ← hd']
    simp [quad, add_mul, Finset.sum_add_distrib]
  | smul s y _ hy =>
    obtain ⟨c, hc, hc'⟩ := hy
    refine ⟨fun r t => s * c r t, fun r t h => by simp [hc _ _ h], ?_⟩
    intro x
    rw [Pi.smul_apply, ← hc']
    simp [quad, mul_assoc, Finset.mul_sum]

private theorem eq_at_axis (c : σ → σ → K) (i : σ) :
    eval (Pi.single i 1) (quad c) = c i i := by
  simp [quad, Pi.single_apply]

private theorem row_at_axis (c : σ → σ → K) (i j : σ) :
    eval (Pi.single i 1) (row c j) = c i j + c j i := by
  simp [row, Pi.single_apply]

/-- Subtract a combination of the spanning products, leaving all missing coefficients fixed. -/
private theorem missing_forms {V : Set (σ → K)} (a : κ → σ × σ)
    (hspan : Submodule.span K (Set.range (mon V ∘ a)) = Submodule.span K (Set.range (mon V)))
    (i k : σ) :
    ∃ c : σ → σ → K, (∀ x ∈ V, eval x (quad c) = 0) ∧
      ∀ r t, (r,t) ∉ Set.range a → c r t = if i = r ∧ k = t then 1 else 0 := by
  obtain ⟨d, hd, he⟩ := represent V a
    (show mon V (i,k) ∈ Submodule.span K (Set.range (mon V ∘ a)) by
      rw [hspan]; exact Submodule.subset_span (Set.mem_range_self _))
  refine ⟨fun r t => (if i = r ∧ k = t then 1 else 0) - d r t, ?_, ?_⟩
  · intro x hx
    have h := he ⟨x,hx⟩
    change eval x (quad d) = x i * x k at h
    have h' := mon_eval (i,k) x
    have heq := sub_eq_zero.mpr (h'.trans h.symm)
    simpa [quad, sub_mul, Finset.sum_sub_distrib] using heq
  · intro r t h
    simp [hd _ _ h]

/-- At an axis point, restrict the first-order equations to the missing directions.
The resulting matrix is the identity. -/
private theorem missing_bound [Infinite K] {V A : Set (σ → K)} (hsub : A ⊆ V)
    {i : σ} (he : Pi.single i 1 ∈ A) (hprime : (vanishingIdeal K A).IsPrime)
    (coords : τ → σ)
    (hind : ∀ P : MvPolynomial τ K, (∀ x ∈ A, eval (x ∘ coords) P = 0) → P = 0)
    (a : κ → σ × σ)
    (hspan : Submodule.span K (Set.range (mon V ∘ a)) = Submodule.span K (Set.range (mon V)))
    (M : Finset σ) (hmissing : ∀ j ∈ M, (i,j) ∉ Set.range a ∧ (j,i) ∉ Set.range a ∧ j ≠ i) :
    Fintype.card τ + M.card ≤ Fintype.card σ := by
  classical
  choose c hc hh using fun k : M => missing_forms a hspan i k.val
  have hrow (k : M) (j : σ) (hj : j ∈ M) :
      eval (Pi.single i 1) (row (c k) j) = if k.val = j then 1 else 0 := by
    obtain ⟨hij, hji, hne⟩ := hmissing j hj
    rw [row_at_axis, hh k _ _ hij, hh k _ _ hji]
    simp [Ne.symm hne]
  rw [← Fintype.card_coe]
  apply quad_rank hprime coords hind c (fun x hx k => hc k x (hsub hx)) he
  intro z
  let h (j : σ) := if hj : j ∈ M then z ⟨j,hj⟩ else 0
  refine ⟨h, ?_⟩
  funext k
  change (∑ j, eval (Pi.single i 1) (row (c k) j) * h j) = z k
  rw [Fintype.sum_eq_single k.val]
  · simp [h, k.property, hrow k k.val k.property]
  · intro j hne
    by_cases hj : j ∈ M
    · rw [hrow k j hj]
      simp [Ne.symm hne]
    · simp [h, hj]

private theorem incidence_bound [Infinite K] [Fintype κ] {V A : Set (σ → K)} (hsub : A ⊆ V)
    {i : σ} (he : Pi.single i 1 ∈ A) (hprime : (vanishingIdeal K A).IsPrime)
    (coords : τ → σ)
    (hind : ∀ P : MvPolynomial τ K, (∀ x ∈ A, eval (x ∘ coords) P = 0) → P = 0)
    (a : κ → σ × σ)
    (hspan : Submodule.span K (Set.range (mon V ∘ a)) = Submodule.span K (Set.range (mon V))) :
    Fintype.card τ + 1 ≤ (Finset.univ.filter (fun k => (a k).1 = i)).card +
      (Finset.univ.filter (fun k => (a k).2 = i)).card := by
  classical
  let L := Finset.univ.filter (fun k => (a k).1 = i)
  let R := Finset.univ.filter (fun k => (a k).2 = i)
  let B := L.image (fun k => (a k).2)
  let D := R.image (fun k => (a k).1)
  have hdiag : (i,i) ∈ Set.range a := by
    by_contra h
    obtain ⟨c, hc, hh⟩ := missing_forms a hspan i i
    have hz := hc _ (hsub he)
    rw [eq_at_axis, hh _ _ h] at hz
    simp at hz
  have hi : i ∈ B ∩ D := by
    obtain ⟨k, hk⟩ := hdiag
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, by simp [L, hk], by simp [hk]⟩,
      Finset.mem_image.mpr ⟨k, by simp [R, hk], by simp [hk]⟩⟩
  have hmissing (j : σ) (hj : j ∈ (B ∪ D)ᶜ) :
      (i,j) ∉ Set.range a ∧ (j,i) ∉ Set.range a ∧ j ≠ i := by
    have hbd := Finset.mem_compl.mp hj
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨k, hk⟩
      exact hbd (Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨k, by simp [L, hk], by simp [hk]⟩)))
    · rintro ⟨k, hk⟩
      exact hbd (Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨k, by simp [R, hk], by simp [hk]⟩)))
    · rintro rfl
      exact hbd (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hi).1))
  have hm := missing_bound hsub he hprime coords hind a hspan (B ∪ D)ᶜ hmissing
  rw [Finset.card_compl] at hm
  have hi' := Finset.card_pos.mpr (show (B ∩ D).Nonempty from ⟨i,hi⟩)
  have hb : B.card ≤ L.card := Finset.card_image_le
  have hd : D.card ≤ R.card := Finset.card_image_le
  have hbd := Finset.card_union_add_card_inter B D
  change Fintype.card τ + 1 ≤ L.card + R.card
  omega

/-- Lemma 5 in adapted coordinates. Each axis point of V lies on a component
with prime vanishing ideal and at least |τ| algebraically independent coordinates.
Counting both endpoints of every chosen coordinate product gives twice the rank. -/
theorem quadratic_rank [Infinite K] {V : Set (σ → K)}
    (A : σ → Set (σ → K)) (hsub : ∀ i, A i ⊆ V)
    (he : ∀ i, Pi.single i 1 ∈ A i)
    (hprime : ∀ i, (vanishingIdeal K (A i)).IsPrime)
    (coords : σ → τ → σ)
    (hind : ∀ i, AlgebraicIndependent K (fun t (x : A i) => x.val (coords i t))) :
    Fintype.card σ * (Fintype.card τ + 1) ≤ 2 * Set.finrank K (Set.range (mon V)) := by
  classical
  obtain ⟨κ, a, ha, hspan, hlin⟩ := exists_linearIndependent' K (mon V)
  let _ := Fintype.ofInjective a ha
  have hr : Set.finrank K (Set.range (mon V)) = Fintype.card κ := by
    unfold Set.finrank
    rw [← hspan, finrank_span_eq_card hlin]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    incidence_bound (hsub i) (he i) (hprime i) (coords i)
      ((independent_coordinates_iff _ _).mp (hind i)) a hspan)
  rw [Finset.sum_const, Finset.sum_add_distrib,
    Finset.sum_card_fiberwise_eq_card_filter _ _ (fun k => (a k).1),
    Finset.sum_card_fiberwise_eq_card_filter _ _ (fun k => (a k).2)] at h
  simpa [hr, two_mul] using h

end Thresholds.Quad
