import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Set.Card

/-! Choosing univariate lifts with distinct fibres over a prescribed finite set. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Bezout
open Polynomial

variable {K : Type*} [Field K]

/-- For degree greater than one the linear term makes the derivative at zero
equal to one, even when the characteristic divides the prescribed degree. -/
private theorem exists_nonzero_derivative (K : Type*) [Field K] (w : ℕ) (hw : 1 ≤ w) :
    ∃ P : K[X], P.natDegree = w ∧ derivative P ≠ 0 := by
  rcases eq_or_lt_of_le hw with rfl | h
  · exact ⟨X, natDegree_X, by simp⟩
  refine ⟨X ^ w + X, ?_, ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa only [natDegree_X, natDegree_X_pow] using h
  · have h0 : (derivative (X ^ w + X : K[X])).eval 0 = 1 := by
      simp [derivative_X_pow, zero_pow (Nat.sub_pos_of_lt h).ne']
    exact fun he => one_ne_zero (h0.symm.trans (by rw [he, eval_zero]))

private theorem count_fibre [IsAlgClosed K] (p : K[X]) (hp : 0 < p.natDegree) (y : K)
    (hy : ∀ a, p.eval a = y → ¬ (derivative p).IsRoot a) :
    Set.Finite {a : K | p.eval a = y} ∧ Set.ncard {a : K | p.eval a = y} = p.natDegree := by
  classical
  have hne : p - C y ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rwa [natDegree_sub_C])
  have hroot (a : K) : (p - C y).IsRoot a ↔ p.eval a = y := by
    rw [IsRoot, eval_sub, eval_C, sub_eq_zero]
  have hnd : (p - C y).roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro a
    rw [count_roots]
    apply le_of_not_gt
    intro ha
    obtain ⟨hr, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot hne).mp ha
    rw [map_sub, derivative_C, sub_zero] at hd
    exact hy a ((hroot a).mp hr) hd
  have hf : {a : K | p.eval a = y} = ((p - C y).roots.toFinset : Set K) := by
    ext a
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, hroot, Set.mem_ofPred_eq]
  rw [hf, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnd,
    IsAlgClosed.card_roots_eq_natDegree, natDegree_sub_C]
  exact ⟨Finset.finite_toSet _, rfl⟩

/-- A translate of P has full distinct fibres on S if its critical values
miss S. Only finitely many translates can fail this condition. -/
theorem choose_lift [IsAlgClosed K] (S : Set K) (hS : S.Finite) (w : ℕ) (hw : 1 ≤ w) :
    ∃ p : Polynomial K, p.natDegree = w ∧ ∀ y ∈ S,
      Set.Finite {a : K | p.eval a = y} ∧ Set.ncard {a : K | p.eval a = y} = w := by
  obtain ⟨P, hP, hd⟩ := exists_nonzero_derivative K w hw
  obtain ⟨c, hc⟩ := ((hS.prod (finite_setOfPred_isRoot hd)).image
    (fun z : K × K => z.1 - P.eval z.2)).exists_notMem
  have hdeg : (P + C c).natDegree = w := natDegree_add_C.trans hP
  refine ⟨P + C c, hdeg, fun y hy => ?_⟩
  rw [← hdeg]
  apply count_fibre _ (hdeg.symm ▸ hw)
  intro a ha hda
  rw [map_add, derivative_C, add_zero] at hda
  rw [eval_add, eval_C] at ha
  exact hc ⟨(y, a), Set.mem_prod.mpr ⟨hy, hda⟩, (eq_sub_iff_add_eq'.mpr ha).symm⟩

end Thresholds.Bezout
