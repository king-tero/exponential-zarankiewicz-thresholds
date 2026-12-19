import Thresholds.Experiment
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Formal polynomials for the vertex equations. The first block contains
the terminal variables, and the second block consists of the y variables. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Clean

open MvPolynomial

variable {K : Type*} [Field K] {L B w d : ℕ}

abbrev Poly (K : Type*) [Field K] (L B : ℕ) := MvPolynomial (Fin L ⊕ Fin B) K

def polyEval (K : Type*) [Field K] (L B : ℕ) :
    Poly K L B →ₐ[K] (Point K L B → K) :=
  AlgHom.pi (A := fun _ : Point K L B => K) (fun x => aeval (Sum.elim x.1 x.2))

theorem polyEval_apply (f : Poly K L B) (x : Point K L B) :
    polyEval K L B f x = eval (Sum.elim x.1 x.2) f := by
  rw [polyEval, AlgHom.pi_apply, aeval_eq_eval]

theorem polyEval_X (K : Type*) [Field K] (L B : ℕ) (i : Fin L ⊕ Fin B) :
    polyEval K L B (X i) = fun x => Sum.elim x.1 x.2 i := by
  funext x
  rw [polyEval_apply, eval_X]

def firstAffine (K : Type*) [Field K] (L B : ℕ) : Submodule K (Poly K L B) :=
  Submodule.span K (insert 1 (Set.range fun i : Fin L => X (.inl i)))

def allAffine (K : Type*) [Field K] (L B : ℕ) : Submodule K (Poly K L B) :=
  firstAffine K L B ⊔ Submodule.span K (Set.range fun i : Fin B => X (.inr i))

def eAffine (K : Type*) [Field K] (B : ℕ) (e : Fin w → Fin L) : Submodule K (Poly K L B) :=
  Submodule.span K (insert 1 (Set.range fun i : Fin w => X (.inl (e i))))

def polyC (K : Type*) [Field K] (L B : ℕ) : Submodule K (Poly K L B) :=
  firstAffine K L B * allAffine K L B

def polyH (K : Type*) [Field K] (B : ℕ) (e : Fin w → Fin L) : Submodule K (Poly K L B) :=
  allAffine K L B ^ 2 ⊔ firstAffine K L B ^ 3 ⊔ eAffine K B e ^ 4

def polyT (K : Type*) [Field K] (L B d : ℕ) : Submodule K (Poly K L B) :=
  restrictTotalDegree (Fin L ⊕ Fin B) K d

theorem polyEval_first (K : Type*) [Field K] (L B : ℕ) :
    (firstAffine K L B).map (polyEval K L B).toLinearMap = first K L B := by
  rw [firstAffine, first, Submodule.map_span, Set.image_insert_eq, ← Set.range_comp,
    Function.comp_def]
  simp only [AlgHom.toLinearMap_apply, map_one, polyEval_X, Sum.elim_inl]

theorem polyEval_all (K : Type*) [Field K] (L B : ℕ) :
    (allAffine K L B).map (polyEval K L B).toLinearMap = allRows K L B := by
  rw [allAffine, allRows, Submodule.map_sup, polyEval_first, Submodule.map_span,
    ← Set.range_comp, Function.comp_def]
  simp only [AlgHom.toLinearMap_apply, polyEval_X, Sum.elim_inr]

/-- Evaluation commutes with products of spaces even over small finite fields. -/
theorem poly_spaces (K : Type*) [Field K] (B : ℕ) (e : Fin w → Fin L) :
    Spaces ((polyH K B e).map (polyEval K L B).toLinearMap)
      ((polyC K L B).map (polyEval K L B).toLinearMap) := by
  rw [polyC, polyH, Submodule.map_sup, Submodule.map_sup, Submodule.map_pow,
    Submodule.map_pow, Submodule.map_mul, polyEval_first, polyEval_all,
    pow_succ (first K L B) 2, pow_two, pow_two]
  exact ⟨le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, le_rfl⟩

private theorem allAffine_le (K : Type*) [Field K] (L B : ℕ) :
    allAffine K L B ≤ polyT K L B 1 := by
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro f (rfl | ⟨i, rfl⟩)
    · exact (mem_restrictTotalDegree _ _ _).mpr (by simp)
    · exact (mem_restrictTotalDegree _ _ _).mpr (totalDegree_X _).le
  · rintro _ ⟨i, rfl⟩
    exact (mem_restrictTotalDegree _ _ _).mpr (totalDegree_X _).le

private theorem firstAffine_le (K : Type*) [Field K] (L B : ℕ) :
    firstAffine K L B ≤ polyT K L B 1 :=
  le_sup_left.trans (allAffine_le K L B)

private theorem eAffine_le (K : Type*) [Field K] (B : ℕ) (e : Fin w → Fin L) :
    eAffine K B e ≤ polyT K L B 1 := by
  apply le_trans _ (firstAffine_le K L B)
  apply Submodule.span_mono
  apply Set.insert_subset_insert
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, rfl⟩

private theorem degree_mul {P Q : Submodule K (Poly K L B)} {m n : ℕ}
    (hP : P ≤ polyT K L B m) (hQ : Q ≤ polyT K L B n) :
    P * Q ≤ polyT K L B (m + n) := by
  refine Submodule.mul_le.mpr fun f hf g hg => (mem_restrictTotalDegree _ _ _).mpr ?_
  exact (totalDegree_mul f g).trans (Nat.add_le_add
    ((mem_restrictTotalDegree _ _ _).mp (hP hf)) ((mem_restrictTotalDegree _ _ _).mp (hQ hg)))

private theorem degree_pow {P : Submodule K (Poly K L B)} (hP : P ≤ polyT K L B 1)
    (n : ℕ) (hn : n ≤ d) : P ^ n ≤ polyT K L B d := by
  have h : P ^ n ≤ polyT K L B n := by
    clear hn
    induction n with
    | zero =>
      rw [pow_zero, Submodule.one_le]
      exact (mem_restrictTotalDegree _ _ _).mpr totalDegree_one.le
    | succ n ih =>
      rw [pow_succ]
      exact degree_mul ih hP
  intro f hf
  exact (mem_restrictTotalDegree _ _ _).mpr (((mem_restrictTotalDegree _ _ _).mp (h hf)).trans hn)

theorem polyC_le (K : Type*) [Field K] (L B : ℕ) :
    polyC K L B ≤ polyT K L B 2 :=
  degree_mul (firstAffine_le K L B) (allAffine_le K L B)

theorem poly_le (K : Type*) [Field K] (B : ℕ) (e : Fin w → Fin L) {d : ℕ} (hd : 4 ≤ d) :
    polyH K B e ≤ polyT K L B d :=
  sup_le (sup_le (degree_pow (allAffine_le K L B) 2 (by omega))
    (degree_pow (firstAffine_le K L B) 3 (by omega))) (degree_pow (eAffine_le K B e) 4 hd)

instance polyT_finite (K : Type*) [Field K] (L B d : ℕ) :
    FiniteDimensional K (polyT K L B d) := by
  unfold polyT
  infer_instance

instance polyC_finite (K : Type*) [Field K] (L B : ℕ) :
    FiniteDimensional K (polyC K L B) :=
  Submodule.finiteDimensional_of_le (polyC_le K L B)

instance polyH_finite (K : Type*) [Field K] (B : ℕ) (e : Fin w → Fin L) :
    FiniteDimensional K (polyH K B e) :=
  Submodule.finiteDimensional_of_le (poly_le K B e (le_refl 4))

end Thresholds.Clean
end
