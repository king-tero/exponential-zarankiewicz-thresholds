import Thresholds.CutSeqDefs
import Thresholds.Bezout

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo
open MvPolynomial

variable {K σ ι : Type*} [Field K] [Fintype σ] [IsAlgClosed K] [Fintype ι]

/-- Adjoining any set of affine linear relations leaves the Bézout bound unchanged. -/
theorem components_with_linear (L : Set (MvPolynomial σ K)) (hL : ∀ f ∈ L, f.totalDegree ≤ 1)
    (f : ι → MvPolynomial σ K) (d : ι → ℕ) (hd : ∀ i, 1 ≤ d i)
    (hf : ∀ i, (f i).totalDegree ≤ d i) :
    (Ideal.span L ⊔ Ideal.span (Set.range f)).minimalPrimes.ncard ≤ ∏ i, d i := by
  obtain ⟨T, hsub, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset L).mp
    (IsNoetherian.noetherian (Ideal.span L))
  change Ideal.span L = Ideal.span (T : Set (MvPolynomial σ K)) at he
  have hb := Bezout.bezout_components
    (Sum.elim (fun p : T => p.val) f) (Sum.elim (fun _ => 1) d)
    (Sum.rec (fun _ => le_rfl) hd) (Sum.rec (fun p => hL _ (hsub p.property)) hf)
  have hr : Set.range (fun p : T => p.val) = (T : Set (MvPolynomial σ K)) :=
    Subtype.range_val (s := (T : Set (MvPolynomial σ K)))
  rw [he]
  simpa only [Set.Sum.elim_range, hr, Ideal.span_union, Fintype.prod_sum_type,
    Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul] using hb

variable {A : ℕ → Type*} {n : ℕ} {g : ∀ i, A i → MvPolynomial σ K} {x : (i : Fin n) → A i}

theorem stage_components (L : Set (MvPolynomial σ K)) (hL : ∀ f ∈ L, f.totalDegree ≤ 1)
    (f : ι → MvPolynomial σ K) (d : ι → ℕ) (hd : ∀ i, 1 ≤ d i)
    (hf : ∀ i, (f i).totalDegree ≤ d i) (e : ℕ → ℕ) (he : ∀ i < n, 1 ≤ e i)
    (hg : ∀ i < n, ∀ a, (g i a).totalDegree ≤ e i) :
    (stage (Ideal.span L ⊔ Ideal.span (Set.range f)) g x).minimalPrimes.ncard ≤
      (∏ i, d i) * ∏ i : Fin n, e i := by
  have hb := components_with_linear L hL
    (Sum.elim f (fun i : Fin n => g i (x i))) (Sum.elim d (fun i : Fin n => e i))
    (Sum.rec hd (fun i => he i i.isLt)) (Sum.rec hf (fun i => hg i i.isLt (x i)))
  simpa only [stage, Set.Sum.elim_range, Ideal.span_union, sup_assoc, Fintype.prod_sum_type,
    Sum.elim_inl, Sum.elim_inr] using hb

end Thresholds.Geo
end
