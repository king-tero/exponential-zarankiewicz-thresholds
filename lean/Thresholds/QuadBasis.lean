import Thresholds.QuadraticRank
import Thresholds.QuadDimension
import Thresholds.QuadTransport

/-! Lemma 5 in arbitrary coordinates, with the hypotheses on the Krull dimensions
of the components through the points of the union. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Quad

open MvPolynomial

section Pullback

variable {K σ τ : Type*} [Field K] [Fintype σ]

/-- A linear left inverse expresses each adapted coordinate in ambient coordinates. -/
private theorem coord_sum [DecidableEq σ] (g : (σ → K) →ₗ[K] (τ → K))
    (x : σ → K) (i : τ) :
    g x i = ∑ j, x j * g (Pi.single j 1) i := by
  have hx : (∑ j, x j • (Pi.single j 1 : σ → K)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h := congrArg g hx
  rw [map_sum] at h
  simpa [Finset.sum_apply] using congrFun h.symm i

/-- Pulling back the point set along an injective linear map cannot increase its
quadratic restriction rank. A left inverse gives ambient lifts of all the products. -/
theorem pullback_rank (e : (τ → K) →ₗ[K] (σ → K))
    (hi : Function.Injective e) (V : Set (σ → K)) :
    Set.finrank K (Set.range (mon (e ⁻¹' V))) ≤ Set.finrank K (Set.range (mon V)) := by
  classical
  obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let f : (e ⁻¹' V) → V := fun x => ⟨e x.val, x.property⟩
  let T := LinearMap.funLeft K K f
  let U := Submodule.span K (Set.range (mon V))
  have hU : Module.Finite K U := Module.Finite.span_of_finite K (Set.finite_range _)
  unfold Set.finrank
  refine le_trans ?_ (Submodule.finrank_map_le T U)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i, k⟩, rfl⟩
  let b := fun j => g (Pi.single j 1)
  refine ⟨∑ j, ∑ r, (b j i * b r k) • mon V (j, r), ?_, ?_⟩
  · exact U.sum_mem (fun j _ => U.sum_mem (fun r _ =>
      U.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))))
  · funext x
    have he (t : τ) : x.val t = ∑ j, e x.val j * b j t :=
      (congrFun (LinearMap.congr_fun hg x.val).symm t).trans (coord_sum g _ t)
    rw [LinearMap.funLeft_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mon, f]
    rw [he i, he k, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring

end Pullback

/-- If each point of V lies on a subset of V with prime vanishing ideal and
Krull dimension at least u, its quadratic restriction rank is at least
(u + 1) times half the dimension of its linear span. -/
theorem quadratic_rank_of_krullDim {K σ : Type*} [Field K] [Infinite K] [Fintype σ]
    {V : Set (σ → K)} {u : ℕ}
    (h : ∀ x ∈ V, ∃ A ⊆ V, x ∈ A ∧ (vanishingIdeal K A).IsPrime ∧
      (u : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K A)) :
    Set.finrank K V * (u + 1) ≤ 2 * Set.finrank K (Set.range (mon V)) := by
  classical
  obtain ⟨S, hSV, hspan, hlin⟩ := exists_linearIndependent K V
  have hsfin : Finite S := hlin.finite
  let _ := Fintype.ofFinite S
  let e := Fintype.linearCombination K (fun i : S => i.val)
  have hi : Function.Injective e := by
    intro x y hxy
    funext i
    exact Fintype.linearIndependent_iffₛ.mp hlin x y hxy i
  have hVR : V ⊆ LinearMap.range e := by
    unfold e
    rw [Fintype.range_linearCombination, Subtype.range_val, hspan]
    exact Submodule.subset_span
  have hdim : Set.finrank K V = Fintype.card S := by
    unfold Set.finrank
    have hc := finrank_span_eq_card hlin
    rw [Subtype.range_val, hspan] at hc
    exact hc
  have he (i : S) : e (Pi.single i 1) = i.val := by
    simp [e, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
  choose A hAV hpt hpr hdimA using fun i : S => h i.val (hSV i.property)
  have hc (i : S) := transport_component e hi ((hAV i).trans hVR) (hpr i)
  choose c hind using fun i : S => component_coords (hc i).1 ((hdimA i).trans (hc i).2)
  have heA (i : S) : Pi.single i 1 ∈ e ⁻¹' A i := by
    rw [Set.mem_preimage, he]
    exact hpt i
  have hr := quadratic_rank (V := e ⁻¹' V) (fun i => e ⁻¹' A i)
    (fun i => Set.preimage_mono (hAV i)) heA (fun i => (hc i).1) c hind
  rw [Fintype.card_fin] at hr
  rw [hdim]
  exact hr.trans (Nat.mul_le_mul_left _ (pullback_rank e hi V))

end Thresholds.Quad
