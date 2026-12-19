import Thresholds.CutSeqDefs

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo

open MvPolynomial
open scoped Classical

variable {K σ : Type*} [Field K] {A : ℕ → Type*} {n : ℕ}

theorem stage_zero (I : Ideal (MvPolynomial σ K)) (g : ∀ i, A i → MvPolynomial σ K)
    (x : (j : Fin 0) → A j) : stage I g x = I := by
  simp [stage]

theorem stage_succ (I : Ideal (MvPolynomial σ K)) (g : ∀ i, A i → MvPolynomial σ K)
    (x : (j : Fin (n + 1)) → A j) :
    stage I g x = stage I g (n := n) (fun i => x i.castSucc) ⊔
      Ideal.span {g n (x (Fin.last n))} := by
  have hr (f : Fin (n + 1) → MvPolynomial σ K) :
      Set.range f = insert (f (Fin.last n)) (Set.range (Fin.init f)) :=
    (congrArg Set.range (Fin.snoc_init_self f).symm).trans (Fin.range_snoc _ _)
  rw [stage, hr, Ideal.span_insert, stage, sup_comm (Ideal.span {_}) _, sup_assoc]
  rfl

variable [Fintype σ] {I : Ideal (MvPolynomial σ K)} {g : ∀ i, A i → MvPolynomial σ K}
    {x : (i : Fin n) → A i} {p : Ideal (MvPolynomial σ K)} {D : ℕ}

/-- Follow a final component backwards. At each cut either its dimension
drops or the equation vanishes on the previous component. -/
theorem chain_bound (E : ℕ → Ideal (MvPolynomial σ K) → Prop)
    (hi : ∀ q ∈ I.minimalPrimes, dim q ≤ D) (hp : p ∈ (stage I g x).minimalPrimes)
    (he : ∀ i < n, ∀ y : (j : Fin i) → A j, ∀ q ∈ (stage I g y).minimalPrimes,
      q ≤ p → E i q) :
    dim p + n ≤ D + (hits (incident I g E) x).card := by
  induction n generalizing p with
  | zero =>
    rw [stage_zero] at hp
    exact (hi p hp).trans (Nat.le_add_right _ _)
  | succ n ih =>
    let y : (j : Fin n) → A j := fun i => x i.castSucc
    have hprime : p.IsPrime := hp.1.1
    have hle := hp.1.2
    rw [stage_succ, sup_le_iff, Ideal.span_singleton_le_iff_mem] at hle
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hle.1
    have hprev := ih hq (fun i hi' z r hr hrq =>
      he i (by omega) z r hr (hrq.trans hqp))
    rw [hits_succ]
    rcases hqp.eq_or_lt with heq | hlt
    · subst q
      have hhit : x (Fin.last n) ∈ incident I g E n y :=
        ⟨p, hq, he n (by omega) y p hq le_rfl, hle.2⟩
      rw [ite_eq_left hhit]
      omega
    · have hdim := dim_strict hq.1.1 hprime hlt
      omega

end Thresholds.Geo
