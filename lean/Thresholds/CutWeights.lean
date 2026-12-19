import Thresholds.BezoutWeighted
import Thresholds.VertexPoly
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo
open Thresholds.Clean Thresholds.Bezout MvPolynomial
variable {K : Type*} [Field K] {R w B : ℕ}

/-- Weights of the three coordinate blocks. -/
def weight (R w B : ℕ) : Fin (R + w) ⊕ Fin B → ℕ :=
  Sum.elim (Fin.append (fun _ : Fin R => 4) (fun _ : Fin w => 3)) (fun _ => 6)

private theorem weight_first (i : Fin (R + w)) :
    weight R w B (.inl i) = 4 ∨ weight R w B (.inl i) = 3 := by
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [weight]

theorem weight_pos (i : Fin (R + w) ⊕ Fin B) : 1 ≤ weight R w B i := by
  rcases i with i | i
  · have := weight_first (B := B) i
    omega
  · simp [weight]

private theorem weight_le (i : Fin (R + w) ⊕ Fin B) : weight R w B i ≤ 6 := by
  rcases i with i | i
  · have := weight_first (B := B) i
    omega
  · exact le_rfl

theorem weight_prod (R w B : ℕ) :
    (∏ i, weight R w B i) = 6 ^ B * 4 ^ R * 3 ^ w := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_add]
  simp [weight, mul_assoc, mul_comm]

section Filtration

variable {σ : Type*} {v : σ → ℕ} {m n : ℕ} {P Q : Submodule K (MvPolynomial σ K)}

private noncomputable def layer (K : Type*) [Field K] (v : σ → ℕ) (d : ℕ) : Submodule K (MvPolynomial σ K) :=
  restrictSupport K {a | Finsupp.weight v a ≤ d}

private theorem le_of_layer {f : MvPolynomial σ K} (hf : f ∈ layer K v m) :
    wdeg v f ≤ m :=
  Finset.sup_le fun _ ha => (mem_restrictSupport_iff K).mp hf ha

private theorem one_in_layer : (1 : MvPolynomial σ K) ∈ layer K v m := by
  simp [layer, mem_restrictSupport_iff]

private theorem var_in_layer {i : σ} (hi : v i ≤ m) : (X i : MvPolynomial σ K) ∈ layer K v m := by
  simpa [layer, mem_restrictSupport_iff, support_X, Finsupp.weight_single] using hi

private theorem mul_layer (hP : P ≤ layer K v m) (hQ : Q ≤ layer K v n) :
    P * Q ≤ layer K v (m + n) := by
  refine (mul_le_mul' hP hQ).trans ?_
  unfold layer
  rw [← restrictSupport_add]
  refine restrictSupport_mono K (Set.add_subset_iff.mpr ?_)
  intro a ha b hb
  change Finsupp.weight v (a + b) ≤ m + n
  rw [map_add]
  exact Nat.add_le_add ha hb

private theorem pow_layer (hP : P ≤ layer K v m) (n : ℕ) : P ^ n ≤ layer K v (m * n) := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact one_in_layer
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact mul_layer ih hP

end Filtration

private theorem first_layer : firstAffine K (R + w) B ≤ layer K (weight R w B) 4 := by
  apply Submodule.span_le.mpr
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact one_in_layer
  · apply var_in_layer
    have := weight_first (B := B) i
    omega

private theorem all_layer : allAffine K (R + w) B ≤ layer K (weight R w B) 6 := by
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ (rfl | ⟨i, rfl⟩)
    · exact one_in_layer
    · exact var_in_layer (weight_le _)
  · rintro _ ⟨i, rfl⟩
    exact var_in_layer (weight_le _)

private theorem terminal_layer :
    eAffine K B (Fin.natAdd R : Fin w → Fin (R + w)) ≤ layer K (weight R w B) 3 := by
  apply Submodule.span_le.mpr
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact one_in_layer
  · exact var_in_layer (by simp [weight])

variable {f : Poly K (R + w) B}

theorem wdeg_C (hf : f ∈ polyC K (R + w) B) :
    wdeg (weight R w B) f ≤ 10 :=
  le_of_layer (mul_layer first_layer all_layer hf)

theorem wdeg_H (hf : f ∈ polyH K B (Fin.natAdd R : Fin w → Fin (R + w))) :
    wdeg (weight R w B) f ≤ 12 := by
  have h : polyH K B (Fin.natAdd R : Fin w → Fin (R + w)) ≤ layer K (weight R w B) 12 :=
    sup_le (sup_le (pow_layer all_layer 2) (pow_layer first_layer 3)) (pow_layer terminal_layer 4)
  exact le_of_layer (h hf)

theorem wdeg_T {d : ℕ} (hf : f ∈ polyT K (R + w) B d) :
    wdeg (weight R w B) f ≤ 6 * d := by
  refine Finset.sup_le fun m hm => ?_
  have hs : m.sum (fun _ e => e) ≤ d := (mem_restrictSupport_iff K).mp hf hm
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine le_trans ?_ (Nat.mul_le_mul_left 6 hs)
  rw [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, Nat.mul_comm 6]
  exact Nat.mul_le_mul_left _ (weight_le _)

theorem totalDegree_C {L : ℕ} {f : Poly K L B} (hf : f ∈ polyC K L B) :
    f.totalDegree ≤ 2 :=
  (mem_restrictTotalDegree _ _ _).mp (polyC_le K L B hf)

theorem totalDegree_H {L : ℕ} {e : Fin w → Fin L} {f : Poly K L B} (hf : f ∈ polyH K B e) :
    f.totalDegree ≤ 4 :=
  (mem_restrictTotalDegree _ _ _).mp (poly_le K B e (le_refl 4) hf)

end Thresholds.Geo

