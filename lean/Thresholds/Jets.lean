import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! First-order rank from algebraic independence by polynomial substitution.
The lowest coefficient in the path parameter works in every characteristic. -/

set_option autoImplicit false
set_option warningAsError true
open MvPolynomial

namespace Thresholds.Quad

variable {K ι σ : Type*} [Field K]

/-- Algebraic independence in the function ring is the absence of polynomial
relations holding at every point of the component. -/
theorem independent_coordinates_iff {τ : Type*} (V : Set (σ → K)) (coord : τ → σ) :
    AlgebraicIndependent K (fun i (x : V) => x.val (coord i)) ↔
      ∀ P : MvPolynomial τ K, (∀ x ∈ V, eval (x ∘ coord) P = 0) → P = 0 := by
  let y := fun i (x : V) => x.val (coord i)
  have heval (P : MvPolynomial τ K) (x : V) :
      aeval y P x = eval (x.val ∘ coord) P := by
    have he : (Pi.evalAlgHom K (fun _ : V => K) x).comp (aeval y) =
        aeval (x.val ∘ coord) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      rfl
    rw [← aeval_eq_eval, ← he]
    rfl
  rw [algebraicIndependent_iff]
  constructor
  · intro h P hp
    apply h
    funext x
    exact (heval P x).trans (hp x.val x.property)
  · intro h P hp
    apply h
    intro x hx
    exact (heval P ⟨x,hx⟩).symm.trans (congrFun hp ⟨x,hx⟩)

private def wt (w : ι → ℕ) (m : ι →₀ ℕ) : ℕ := ∑ i ∈ m.support, w i * m i

private theorem lowest_coeff {w : ι → ℕ} {m : ι →₀ ℕ} {n : ℕ} (hw : n ≤ wt w m)
    (g : ι → Polynomial K) (r : K) :
    (aeval (fun i => Polynomial.X ^ w i * g i) (monomial m r)).coeff n =
      if wt w m = n then eval (fun i => Polynomial.constantCoeff (g i)) (monomial m r)
      else 0 := by
  rw [aeval_monomial, eval_monomial, Polynomial.algebraMap_apply]
  simp only [Finsupp.prod, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  change n ≤ ∑ i ∈ m.support, w i * m i at hw
  unfold wt
  split
  · rename_i h
    have he := le_antisymm h hw
    rw [ite_eq_left he, he, Nat.sub_self, ← Polynomial.constantCoeff_apply, map_prod]
    simp [map_pow]
  · rename_i h
    rw [ite_eq_right (ne_of_gt (lt_of_not_ge h)), mul_zero]

/-- A nonzero relation would give a nonzero test polynomial on the initial coefficients. -/
theorem weighted_jet (w : ι → ℕ) (F : ι → MvPolynomial σ K)
    (htest : ∀ Q : MvPolynomial ι K, Q ≠ 0 →
      ∃ (path : σ → Polynomial K) (g : ι → Polynomial K),
        (∀ i, aeval path (F i) = Polynomial.X ^ w i * g i) ∧
        eval (fun i => Polynomial.constantCoeff (g i)) Q ≠ 0) :
    AlgebraicIndependent K F := by
  classical
  rw [algebraicIndependent_iff]
  intro P hp
  by_contra hn
  obtain ⟨m, hm, hmin⟩ := P.support.exists_min_image (wt w) (support_nonempty.mpr hn)
  let Q := ∑ a ∈ P.support, if wt w a = wt w m then monomial a (P.coeff a)
                            else (0 : MvPolynomial ι K)
  have hq : Q ≠ 0 := by
    intro h
    apply (mem_support_iff.mp hm)
    have hcoeff := congrArg (fun p : MvPolynomial ι K => p.coeff m) h
    change Q.coeff m = (0 : MvPolynomial ι K).coeff m at hcoeff
    unfold Q at hcoeff
    rw [coeff_sum, Finset.sum_eq_single_of_mem m hm] at hcoeff
    · simpa [coeff_monomial] using hcoeff
    · intro a _ ha
      split <;> simp [coeff_monomial, ha]
  obtain ⟨path, g, hpath, hnonzero⟩ := htest Q hq
  have hz := congrArg (aeval path) hp
  rw [aeval_eq_bind₁, aeval_bind₁, map_zero] at hz
  simp_rw [hpath] at hz
  have he := congrArg (fun f : Polynomial K => f.coeff (wt w m)) hz
  rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at he
  apply hnonzero
  unfold Q
  rw [map_sum, ← he]
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [lowest_coeff (hmin a ha)]
  split <;> simp

private theorem card_bound [Fintype ι] [Fintype σ] {F : ι → MvPolynomial σ K}
    (h : AlgebraicIndependent K F) : Fintype.card ι ≤ Fintype.card σ := by
  have hc := h.lift_cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at hc
  simpa [Cardinal.mk_fintype] using hc

variable {τ : Type*} [Fintype ι] [Fintype σ] [Fintype τ]

/-- A single polynomial detects an open set of surjective specializations. -/
theorem open_solutions (J : Matrix ι σ (MvPolynomial σ K)) (p : σ → K)
    (hp : Function.Surjective (J.map (eval p)).mulVec) :
    ∃ d : MvPolynomial σ K, eval p d ≠ 0 ∧ ∀ x : σ → K, eval x d ≠ 0 →
      Function.Surjective (J.map (eval x)).mulVec := by
  classical
  choose w hw using fun i : ι => hp (Pi.single i 1)
  let H : Matrix σ ι (MvPolynomial σ K) := Matrix.of fun j i => C (w i j)
  have he : (J * H).map (eval p) = 1 := by
    ext i j
    have h := congrFun (hw j) i
    simpa [H, Matrix.mul_apply, Matrix.one_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      using h
  refine ⟨(J * H).det, ?_, ?_⟩
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, he, Matrix.det_one]
    exact one_ne_zero
  intro x hx z
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul] at hx
  let A := J.map (eval x) * H.map (eval x)
  refine ⟨(H.map (eval x)).mulVec (A⁻¹.mulVec z), ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hx), Matrix.one_mulVec]

noncomputable def line (x h : σ → K) : σ → Polynomial K :=
  fun j => Polynomial.C (x j) + Polynomial.X * Polynomial.C (h j)

/-- A direct bound on the number of independent rows at an arbitrary chosen point. -/
theorem jet_rank [Infinite K] {V : Set (σ → K)} (hV : (vanishingIdeal K V).IsPrime)
    (coord : τ → σ)
    (hind : ∀ P : MvPolynomial τ K, (∀ x ∈ V, eval (x ∘ coord) P = 0) → P = 0)
    (F : ι → MvPolynomial σ K) (J : Matrix ι σ (MvPolynomial σ K))
    (hexp : ∀ x ∈ V, ∀ h : σ → K, ∀ i : ι, ∃ g : Polynomial K,
      aeval (line x h) (F i) = Polynomial.X * g ∧
      Polynomial.constantCoeff g = (J.map (eval x)).mulVec h i)
    {p : σ → K} (hp : p ∈ V) (hrank : Function.Surjective (J.map (eval p)).mulVec) :
    Fintype.card τ + Fintype.card ι ≤ Fintype.card σ := by
  classical
  rw [← Fintype.card_sum]
  obtain ⟨D, hd, hopen⟩ := open_solutions J p hrank
  have hd' : D ∉ vanishingIdeal K V := by
    intro h
    exact hd (by simpa [aeval_eq_eval] using (mem_vanishingIdeal_iff.mp h p hp))
  let w : τ ⊕ ι → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  apply card_bound (F := Sum.elim (fun t => X (coord t)) F)
  apply weighted_jet w
  intro Q hn
  have htest : ∃ v : τ ⊕ ι → K, eval v Q ≠ 0 := by
    by_contra! hz
    exact hn (MvPolynomial.funext (fun x => by simp [hz x]))
  obtain ⟨v, hv⟩ := htest
  let z : ι → K := v ∘ Sum.inr
  let a : τ ⊕ ι → MvPolynomial τ K := Sum.elim X (fun i => C (z i))
  let P := bind₁ a Q
  have heval (y : τ → K) : eval y P = eval (Sum.elim y z) Q := by
    have he := aeval_bind₁ y a Q
    simp only [aeval_eq_eval] at he
    have ha : (fun i => eval y (a i)) = Sum.elim y z := by
      funext i
      cases i <;> simp [a]
    rw [ha] at he
    exact he
  have hne : rename coord P ∉ vanishingIdeal K V := by
    intro h
    have hzero : P = 0 := by
      apply hind
      intro x hx
      have he := mem_vanishingIdeal_iff.mp h x hx
      simpa [aeval_eq_eval, eval_rename] using he
    apply hv
    have hv' : v = Sum.elim (v ∘ Sum.inl) z := by funext i; cases i <;> rfl
    rw [hv', ← heval, hzero, map_zero]
  have hprod : D * rename coord P ∉ vanishingIdeal K V :=
    fun h => (hV.mem_or_mem h).elim hd' hne
  rw [mem_vanishingIdeal_iff] at hprod
  push Not at hprod
  obtain ⟨x, hx, hnon⟩ := hprod
  rw [aeval_eq_eval, map_mul, eval_rename, heval] at hnon
  obtain ⟨hxD, hxP⟩ := mul_ne_zero_iff.mp hnon
  obtain ⟨h, hh⟩ := hopen x hxD z
  choose g hg hc using hexp x hx h
  let G := Sum.elim (line x h ∘ coord) g
  refine ⟨line x h, G, ?_, ?_⟩
  · rintro (t|i)
    · simp [w, G]
    · simpa [w, G] using hg i
  · have hG : (fun i => Polynomial.constantCoeff (G i)) = Sum.elim (x ∘ coord) z := by
      funext i
      cases i with
      | inl t => simp [G, line]
      | inr i => exact (hc i).trans (congrFun hh i)
    rw [hG]
    exact hxP

end Thresholds.Quad
