import Thresholds.CutWeights
import Thresholds.Clean
import Thresholds.Cuts

/-! The finite-set conclusion of Lemma 6, including scalar extension. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo

open MvPolynomial Thresholds.Clean Thresholds.Bezout

variable {K L : Type*} [Field K] [Field L] {B R P N w T : ℕ}

def cutSpaces (K : Type*) [Field K] (B R P N w T : ℕ) :
    Fin P ⊕ Fin (N+w) → Submodule K (Poly K (R+w) B) :=
  family P (polyC K (R+w) B) (afterFirst K B N T (Fin.natAdd R))

def cutDegrees (P N w T : ℕ) : Fin P ⊕ Fin (N+w) → ℕ :=
  Sum.elim (fun _ => 10) (Fin.append (fun _ => 12) (fun i => 6 * terminalDegree T (w-i.val)))

theorem cutDegrees_pos (i : Fin P ⊕ Fin (N+w)) : 1 ≤ cutDegrees P N w T i := by
  rcases i with i | i
  · exact (by decide : 1 ≤ 10)
  simp only [cutDegrees, Sum.elim_inr]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    decide
  · rw [Fin.append_right]
    have := (terminalDegree_spec T (show 0 < w - j.val by omega)).1
    omega

theorem prod_terminal_reverse (w T : ℕ) :
    (∏ i : Fin w, terminalDegree T (w-i.val)) =
      ∏ i ∈ Finset.Icc 1 w, terminalDegree T i := by
  refine Finset.prod_bij (fun i _ => w - i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    rw [Finset.mem_Icc]
    omega
  · intro i _ j _ hij
    exact Fin.ext (by omega)
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨⟨w-i, by omega⟩, Finset.mem_univ _, by simp only; omega⟩


theorem cutDegrees_prod (P N w T : ℕ) :
    (∏ i, cutDegrees P N w T i) = 10^P * 12^N * 6^w *
      ∏ i ∈ Finset.Icc 1 w, terminalDegree T i := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_add]
  simp only [cutDegrees, Sum.elim_inl, Sum.elim_inr, Fin.append_left, Fin.append_right,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prod_terminal_reverse, mul_assoc]

theorem wdeg_cut {f : Poly K (R+w) B} {i : Fin P ⊕ Fin (N+w)}
    (h : f ∈ cutSpaces K B R P N w T i) :
    wdeg (weight R w B) f ≤ cutDegrees P N w T i := by
  rcases i with i | i
  · exact wdeg_C h
  simp only [cutSpaces, family, Sum.elim_inr, afterFirst] at h
  simp only [cutDegrees, Sum.elim_inr]
  revert h
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Fin.append_left]
    exact wdeg_H
  · rw [Fin.append_right, Fin.append_right]
    exact wdeg_T

theorem wdeg_map {σ : Type*} (φ : K →+* L) (w : σ → ℕ) (f : MvPolynomial σ K) :
    wdeg w (map φ f) = wdeg w f := by
  unfold wdeg weightedTotalDegree
  rw [support_map_of_injective _ φ.injective]


/-- No characteristic restriction is needed for the finite-set assertion. -/
theorem cut_width [IsAlgClosed L] (φ : K →+* L)
    (f : Fin P ⊕ Fin (N+w) → Poly K (R+w) B)
    (hf : ∀ i, f i ∈ cutSpaces K B R P N w T i)
    (hs : P + N = B + R) (hfin : (zeros (fun i => map φ (f i))).Finite) :
    ((zeros (fun i => map φ (f i))).ncard : ℝ) ≤
      2 ^ (B + R + w) * (3 / 2) ^ R * (5 / 6) ^ P *
        ∏ i ∈ Finset.Icc 1 w, (terminalDegree T i : ℝ) := by
  have h := weighted_bezout (fun i => map φ (f i)) (cutDegrees P N w T)
    (weight R w B) cutDegrees_pos weight_pos
    (fun i => (wdeg_map φ _ _).le.trans (wdeg_cut (hf i))) hfin
  rw [weight_prod, cutDegrees_prod] at h
  apply weighted_degree_width (M := B + R) rfl rfl (by omega)
  rw [show B + R - P = N by omega]
  exact_mod_cast h

end Thresholds.Geo

