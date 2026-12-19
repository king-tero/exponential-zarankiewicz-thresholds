import Thresholds.ColourDefs

/-! Reindexing the simultaneous clean event as three independent blocks. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Colour
open Thresholds.Clean Thresholds.Geo

/-- The retained vertex set has size close to `q^S` and is independent
on tuples of length at most `J`. -/
def niceAt (K : Type*) [Field K] [Fintype K] (B R P S w T J : ℕ)
    (c : Fin P → Aux K B R w) (z : Geo.Draw K B R S w T) : Prop :=
  ∃ Y : Set (Point K (R+w) B), Y ⊆ solutions c z.1 z.2 ∧
    |(Y.ncard : ℝ) - (Fintype.card K : ℝ)^S| ≤
      2 * (Fintype.card K : ℝ)^S / Real.sqrt (Fintype.card K) ∧
    strong K (evaluation K (polyH K B (Fin.natAdd R : Fin w → Fin (R+w)))) J Y

abbrev nice (K : Type*) [Field K] [Fintype K] (B R P S w T : ℕ)
    (c : Fin P → Aux K B R w) (z : Geo.Draw K B R S w T) : Prop :=
  niceAt K B R P S w T S c z

variable {K : Type*} [Field K] {B R P S w T d : ℕ}

/-- Split the dependent tuple of formal equations at the two block boundaries. -/
private def drawEquiv :
    (Fin P → Aux K B R w) × Geo.Draw K B R S w T ≃
      ((i : Fin P ⊕ Fin (S+w)) → ↥(cutSpaces K B R P S w T i)) where
  toFun a i := ⟨system a.1 a.2.1 a.2.2 i, system_fits _ _ _ _⟩
  invFun f := (fun i => f (.inl i),
    (fun j => ⟨(f (.inr (Fin.castAdd w j))).val, by
      simpa only [cutSpaces, family, Sum.elim_inr, afterFirst, Fin.append_left] using
        (f (.inr (Fin.castAdd w j))).property⟩),
    (fun j => ⟨(f (.inr (Fin.natAdd S j))).val, by
      simpa only [cutSpaces, family, Sum.elim_inr, afterFirst, Fin.append_right] using
        (f (.inr (Fin.natAdd S j))).property⟩))
  left_inv a := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i
      apply Subtype.ext
      simp only [system, Sum.elim_inr, Fin.append_left]
    · funext i
      apply Subtype.ext
      simp only [system, Sum.elim_inr, Fin.append_right]
  right_inv f := by
    funext i
    apply Subtype.ext
    rcases i with i | i
    · rfl
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [system, Sum.elim_inr, Fin.append_left]
    · simp only [system, Sum.elim_inr, Fin.append_right]

private theorem nice_prob (K : Type*) [Field K] [Fintype K] (B R P S w T J : ℕ) :
    prob {a : (Fin P → Aux K B R w) × Geo.Draw K B R S w T |
      ¬ niceAt K B R P S w T J a.1 a.2} =
    prob ((retained (polyEval K (R+w) B).toLinearMap
      (polyH K B (Fin.natAdd R : Fin w → Fin (R+w))) J ((Fintype.card K : ℝ)^S)
      (Real.sqrt (Fintype.card K)) (cutSpaces K B R P S w T))ᶜ) := by
  rw [← prob_equiv drawEquiv]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, retained, niceAt,
    Set.subset_def, solutions, drawEquiv, Equiv.coe_fn_mk, system, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, Fin.forall_fin_add, Fin.append_left, Fin.append_right, AlgHom.toLinearMap_apply,
    strong, evaluation]

/-- The number of terminal equations and their degree parameter may be
chosen independently of the length of the tuples to be retained. -/
theorem nice_failure_at (K : Type*) [Field K] [Fintype K] {S J w T : ℕ}
    (hS : 32 ≤ S) (hJ : J ≤ S) (hw : 21 * Real.sqrt (S : ℝ) ≤ w)
    (hq : 2*S < Fintype.card K) :
    let B := yCount S J
    let R := cubicRows J
    let P := lowerCuts J
    prob {a : (Fin P → Aux K B R w) × Geo.Draw K B R S w T |
      ¬ niceAt K B R P S w T J a.1 a.2} ≤ 36 / Real.sqrt (Fintype.card K) := by
  intro B R P
  rw [nice_prob]
  let e : Fin w → Fin (R+w) := Fin.natAdd R
  exact formal_draw _ (poly_spaces K B e) (afterFirst_le K B S T e)
    rfl rfl rfl (yCount_sum hJ w) hS hJ hw hq

/-- The failure probability for the explicit product of the auxiliary,
main and terminal equations equals the one controlled by Lemma 10. -/
theorem nice_failure (K : Type*) [Field K] [Fintype K] (hd : 2 ≤ d) (hS : 32 ≤ S)
    (hq : 2*S < Fintype.card K) :
    let B := yCount S S
    let R := cubicRows S
    let P := lowerCuts S
    let T := mainTarget d S
    let w := extensionRows d S
    prob {a : (Fin P → Aux K B R w) × Geo.Draw K B R S w T |
      ¬ nice K B R P S w T a.1 a.2} ≤ 36 / Real.sqrt (Fintype.card K) :=
  nice_failure_at K (T := mainTarget d S) hS le_rfl (extension_lower hd (by omega)) hq

end Thresholds.Colour
end
