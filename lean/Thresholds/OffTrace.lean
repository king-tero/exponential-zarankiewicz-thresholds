import Thresholds.OffDefs

/-! The trace of a positive matrix power as a sum over all closed walks. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Off

variable {X : Type*} {n : ℕ}

/-- The tuple lists the initial vertices of the edges, with final vertex z. -/
private noncomputable def pathWeight (A : Matrix X X ℝ) (f : Fin (n+1) → X) (z : X) : ℝ :=
  (∏ i : Fin n, A (f i.castSucc) (f i.succ)) * A (f (Fin.last n)) z

private theorem path_cons (A : Matrix X X ℝ) (x : X) (f : Fin (n+1) → X) (z : X) :
    pathWeight A (Fin.cons x f) z = A x (f 0) * pathWeight A f z := by
  rw [pathWeight, pathWeight, Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ,
    Fin.cons_last, mul_assoc]

variable [Fintype X]

private theorem sum_cons (F : (Fin (n+1) → X) → ℝ) :
    ∑ f, F f = ∑ x : X, ∑ g : Fin n → X, F (Fin.cons x g) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp F, Fintype.sum_prod_type]
  rfl

variable [DecidableEq X]

private theorem entry_paths (A : Matrix X X ℝ) (n : ℕ) (x z : X) :
    (A^(n+1)) x z = ∑ g : Fin n → X, pathWeight A (Fin.cons x g) z := by
  induction n generalizing x with
  | zero => simp [pathWeight]
  | succ n ih =>
    rw [pow_succ' A (n+1), Matrix.mul_apply, sum_cons]
    apply Finset.sum_congr rfl
    intro y _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [path_cons, Fin.cons_zero]

/-- Closing each path at its starting vertex gives the cyclic product. -/
theorem walk_trace_succ (A : Matrix X X ℝ) (n : ℕ) :
    (∑ f : Fin (n+1) → X, ∏ i, A (f i) (f (i+1))) = Matrix.trace (A^(n+1)) := by
  have hstep (i : Fin n) : i.castSucc + 1 = i.succ :=
    Fin.ext (Fin.val_add_one_of_lt (Fin.castSucc_lt_last i))
  have h (f : Fin (n+1) → X) : (∏ i, A (f i) (f (i+1))) = pathWeight A f (f 0) := by
    rw [Fin.prod_univ_castSucc, Fin.last_add_one]
    simp only [hstep, pathWeight]
  simp_rw [h]
  rw [sum_cons, Matrix.trace]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply, entry_paths]
  simp only [Fin.cons_zero]

theorem walk_trace (A : Matrix X X ℝ) : walkSum A = Matrix.trace (A^16) :=
  walk_trace_succ A 15

end Thresholds.Off
