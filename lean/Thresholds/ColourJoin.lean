import Thresholds.ColourDefs

/-! Joining the main equations in the vertex space with a second independent draw. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Colour
open Thresholds.Geo Thresholds.Clean

/-- The available polynomials include the constant one. -/
theorem main_one (K : Type*) [Field K] (B R w : ℕ) :
    ∃ a : MainEq K B R w, ∀ x,
      evaluation K (polyH K B (Fin.natAdd R : Fin w → Fin (R+w))) x a = 1 := by
  have h : 1 ∈ allAffine K (R+w) B :=
    Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert _ _))
  have hh : 1 ∈ polyH K B (Fin.natAdd R : Fin w → Fin (R+w)) := by
    rw [polyH, pow_two]
    refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    simpa using Submodule.mul_mem_mul h h
  refine ⟨⟨1, hh⟩, fun x => ?_⟩
  change polyEval K (R+w) B 1 x = 1
  rw [map_one]
  rfl

variable {K : Type*} [Field K] [Fintype K] {B R P S w T : ℕ}

/-- Reordering the second draw next to the main equations produces the
intersection experiment with twice as many main equations. -/
theorem main_failure (c : Fin P → Aux K B R w) (hq : 5 ≤ Fintype.card K)
    (hN : P+(S+S) = B+R) (hc : goodCone (AlgebraicClosure K) (S+S) c)
    (hS : 2 ≤ S) (hSB : S ≤ B-P) (hT : 2*(B+R)^2 ≤ T) (hw : w = extra S T R) :
    prob {z : Geo.Draw K B R S w T × (Fin S → MainEq K B R w) |
      ⌊width B R P w T⌋₊ < {x | x ∈ solutions c z.1.1 z.1.2 ∧
        ∀ i, evaluation K (polyH K B (Fin.natAdd R : Fin w → Fin (R+w))) x (z.2 i) = 0}.ncard} ≤
      Geo.failure (Fintype.card K) (B+R+w) w T := by
  let e : Geo.Draw K B R S w T × (Fin S → MainEq K B R w) ≃ Geo.Draw K B R (S+S) w T :=
    (Equiv.prodComm _ _).trans ((Equiv.prodAssoc _ _ _).symm.trans
      ((Fin.appendEquiv S S).prodCongr (Equiv.refl _)))
  have h := excess_probability (AlgebraicClosure K) hq hN hc hS hSB hT hw
  rw [← prob_equiv e] at h
  refine (prob_mono ?_).trans h
  intro z hz
  change width B R P w T < ((solutions c (Fin.append z.2 z.1.1) z.1.2).ncard : ℝ)
  have he : solutions c (Fin.append z.2 z.1.1) z.1.2 =
      {x | x ∈ solutions c z.1.1 z.1.2 ∧
        ∀ i, polyEval K (R+w) B (z.2 i).val x = 0} := by
    ext x
    simp only [solutions, Set.mem_ofPred_eq, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
    tauto
  rw [he]
  exact Nat.lt_of_floor_lt hz

end Thresholds.Colour
