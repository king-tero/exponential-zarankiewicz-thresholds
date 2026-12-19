import Thresholds.OrbitRank
import Thresholds.OrbitQuad
import Thresholds.OrbitProjection
import Thresholds.LeadTransport
import Thresholds.LeadChance
import Thresholds.CutTrace

/-! The quadratic probability estimate for a fixed component of the leading locus. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo
open MvPolynomial Thresholds.Clean

/-- The leading map on the vertex space realizes each product of two y coordinates. -/
private theorem lift_quad (K : Type*) [Field K] (R w : ℕ) {B : ℕ} (i k : Fin B) :
    ∃ f : polyH K B (Fin.natAdd R : Fin w → Fin (R+w)),
      lead K R w B 6 f.val = X (.inr i) * X (.inr k) := by
  have h (t : Fin B) : X (.inr t) ∈ allAffine K (R+w) B :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self t))
  have hm : X (.inr i) * X (.inr k) ∈ polyH K B (Fin.natAdd R : Fin w → Fin (R+w)) := by
    rw [polyH, pow_two]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mul_mem_mul (h i) (h k)))
  have hh : X (.inr i) * X (.inr k) ∈ weightedHomogeneousSubmodule K (fibreWt R w B) 6 :=
    (isWeightedHomogeneous_X K (fibreWt R w B) (.inr i)).mul
      (isWeightedHomogeneous_X K (fibreWt R w B) (.inr k))
  refine ⟨⟨_, hm⟩, ?_⟩
  rw [lead, LinearMap.comp_apply, weightedHomogeneousComponent_of_mem hh, ite_eq_left rfl,
    AlgHom.toLinearMap_apply, map_mul]
  simp [dropE]

variable {L : Type*} [Field L] [IsAlgClosed L] {R B u j : ℕ} {p : Ideal (Poly L R B)}

/-- Conjugating the evaluation at a lift of each orbit point gives a K-linear
restriction whose image contains the quadratic coordinate functions. -/
theorem quadratic_bound (K : Type*) [Field K] [Fintype K] [Algebra K L] (w : ℕ)
    (hp : p.IsPrime) (hi : indepOn p Sum.inr u)
    (hj : j ≤ B - Module.finrank K (ann K (orbit K p Sum.inr))) :
    Clean.prob {f : polyH K B (Fin.natAdd R : Fin w → Fin (R+w)) |
      map (algebraMap K L) (lead K R w B 6 f.val) ∈ p} ≤
      (Fintype.card K : ℝ) ^ (-((j : ℝ) * ((u : ℝ)+1)/2)) := by
  classical
  let V := orbit K p Sum.inr
  choose x hx g hg using fun y : V => y.property
  let H := polyH K B (Fin.natAdd R : Fin w → Fin (R+w))
  let F : H →ₗ[K] (V → L) := LinearMap.pi fun y =>
    (g y).toLinearMap.comp ((aeval (R := K) (x y)).toLinearMap.comp
      ((lead K R w B 6).comp H.subtype))
  have hF (f : H) (y : V) : F f y = g y (aeval (x y) (lead K R w B 6 f.val)) := rfl
  let : Finite H := Module.finite_of_finite K
  refine (prob_mono ?_).trans (restriction_lower (L := L) F 0 ?_)
  · intro f hf
    funext y
    have hv := mem_zeroLocus_iff.mp (hx y) _ hf
    rw [aeval_eq_eval, eval_map] at hv
    rw [hF, aeval_def, hv, map_zero]
    rfl
  have hm : Set.range (Quad.mon V) ⊆ Set.range F := by
    rintro _ ⟨⟨i, k⟩, rfl⟩
    obtain ⟨f, hf⟩ := lift_quad K R w i k
    refine ⟨f, ?_⟩
    funext y
    rw [hF, hf, map_mul, aeval_X, aeval_X, map_mul]
    simp only [Quad.mon, hg y]
  have hfin := restriction_finite (L := L) F
  have hr : Set.finrank L (Set.range (Quad.mon V)) ≤ Set.finrank L (Set.range F) :=
    Submodule.finrank_mono (Submodule.span_mono hm)
  have hj' : j ≤ Set.finrank L V := by
    apply hj.trans
    simpa using ann_rank (K := K) (orbit_frob K p Sum.inr)
  have hq := Quad.quadratic_rank_of_coords (orbit_coords K hp hi)
  have hle : j * (u+1) ≤ 2 * Set.finrank L (Set.range F) :=
    (Nat.mul_le_mul_right _ hj').trans (hq.trans (Nat.mul_le_mul_left _ hr))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ 2]
  exact_mod_cast hle

end Thresholds.Geo
