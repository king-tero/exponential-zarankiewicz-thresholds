import Thresholds.Bands
import Thresholds.LocalDimension
import Thresholds.RankBarrier
import Thresholds.VectorQuotient
import Thresholds.Weights

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds

open MvPolynomial

variable {K σ α : Type*} [Field K] {s N : ℕ}
variable {p : σ → K} {w : σ → ℝ} {d : α → ℝ}
variable {f : α → MvPolynomial σ K} {z : Fin N → MvPolynomial σ K}

/-- The auxiliary equations together with the indexed equations chosen by T. -/
def selectedFamily (f : α → MvPolynomial σ K) (z : Fin N → MvPolynomial σ K)
    (T : Finset (Fin N)) : α ⊕ T → MvPolynomial σ K :=
  Sum.elim f fun i => z i

private lemma selected_eval (hf : ∀ i, eval p (f i) = 0) (hz : ∀ i, eval p (z i) = 0)
    (T : Finset (Fin N)) : ∀ i, eval p (selectedFamily f z T i) = 0 := by
  rintro (i|i)
  · exact hf i
  · exact hz i

private lemma weight_mono [Fintype σ] {a b : ℝ} {g : MvPolynomial σ K}
    (hg : weightBound w g a) (h : a ≤ b) : weightBound w g b :=
  fun m hm => (hg m hm).trans h

variable [Fintype σ] [Fintype α]

/-- Freezing the coordinates of weight at most t makes every equation of that weight
redundant. The other equations, including indexed ones if t < 1, pay for the dimension. -/
theorem nonnegative_gap (hcard : Fintype.card σ = Fintype.card α + s)
    (hw : ∀ j, 0 < w j) (hf : ∀ i, eval p (f i) = 0) (hz : ∀ i, eval p (z i) = 0)
    (hfd : ∀ i, weightBound w (f i) (d i)) (hzd : ∀ i, weightBound w (z i) 1)
    {T : Finset (Fin N)} (hT : T.card = s)
    (hi : isolatesGeometrically p (selectedFamily f z T)) (t : ℝ) :
    0 ≤ weightGap s w d t := by
  let g : {j // w j ≤ t} ⊕ {i // t < d i} ⊕ {_i : T // t < 1} → MvPolynomial σ K :=
    Sum.elim (freezeGen p w t) (Sum.elim (fun i => f i) (fun i => z i.val))
  let J := Ideal.span (Set.range g)
  have hj : freezeIdeal p w t ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Ideal.subset_span (Set.mem_range.mpr ⟨Sum.inl j,rfl⟩)

  have hg : ∀ i, eval p (g i) = 0 := by
    rintro (j|i|i)
    · simp [g, freezeGen]
    · exact hf _
    · exact hz _
  have hmem : ∀ i, selectedFamily f z T i ∈ J := by
    rintro (i|i)
    · rcases le_or_gt (d i) t with h|h
      · exact hj (weightBound_mem_freezeIdeal hw (hf i) (weight_mono (hfd i) h))
      · exact Ideal.subset_span (Set.mem_range.mpr ⟨Sum.inr (Sum.inl ⟨i,h⟩), rfl⟩)
    · rcases le_or_gt 1 t with h|h
      · exact hj (weightBound_mem_freezeIdeal hw (hz i) (weight_mono (hzd i) h))
      · exact Ideal.subset_span (Set.mem_range.mpr ⟨Sum.inr (Sum.inr ⟨i,h⟩), rfl⟩)
  have h := geometric_card_le hi (selected_eval hf hz T) g hg hmem
  rw [Fintype.card_sum, Fintype.card_sum, ← upTo, Fintype.card_subtype (fun _ : T => t < 1)] at h
  have hd := complementary_count d t
  unfold weightGap
  split
  · rename_i ht
    simp [not_lt.mpr ht] at h
    omega
  · rename_i ht
    simp [lt_of_not_ge ht, hT] at h
    omega

/-- At levels t and 2t, the same linear forms are used for every choice T.
Only equations above the second level survive without linearization. -/
private theorem rank_at_two_levels
    (hw : ∀ j, 0 < w j) (hf : ∀ i, eval p (f i) = 0) (hz : ∀ i, eval p (z i) = 0)
    (hfd : ∀ i, weightBound w (f i) (d i)) (hzd : ∀ i, weightBound w (z i) 1)
    (hi : ∀ T : Finset (Fin N), T.card = s → isolatesGeometrically p (selectedFamily f z T))
    {t : ℝ} (ht : 1 / 2 ≤ t) :
    ∃ (A B : ℕ) (v : Fin N → Fin B → K),
      upTo d t + A ≤ upTo d (2*t) ∧ upTo w t + (A + B) = upTo w (2*t) ∧
      ∀ T : Finset (Fin N), T.card = s →
        Fintype.card σ + upTo d (2*t) ≤ upTo w t + Fintype.card α +
          (A + Set.finrank K (Set.range (fun i : T => v i))) := by
  have ht0 : 0 < t := by linarith
  let L := weightLinear p w t
  have hL : ∀ v, eval p (L v) = 0 := by
    intro v
    simp [L, weightLinear_apply]
  choose u hu using fun i : {i // t < d i ∧ d i ≤ 2*t} =>
    weightBound_linearize hw ht0 (hf i) (weight_mono (hfd i) i.property.2)
  choose Z hZ using fun i : Fin N =>
    weightBound_linearize hw ht0 (hz i) (weight_mono (hzd i) (by linarith))
  obtain ⟨A,B,v,hA,hB,hAB⟩ := quotient_ranks (K := K) u Z
  rw [Module.finrank_pi] at hB
  refine ⟨A,B,v,(Nat.add_le_add_left hA _).trans_eq (band_count d ht0.le), ?_, ?_⟩
  · rw [hB, band_count w ht0.le]
  intro T hT

  let g : {j // w j ≤ t} ⊕ {i // 2*t < d i} → MvPolynomial σ K :=
    Sum.elim (freezeGen p w t) (fun i => f i)
  let J := Ideal.span (Set.range g)
  have hj : freezeIdeal p w t ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Ideal.subset_span (Set.mem_range.mpr ⟨Sum.inl j,rfl⟩)
  have hg : ∀ i, eval p (g i) = 0 := by
    rintro (j|i)
    · simp [g, freezeGen]
    · exact hf _
  let U := Submodule.span K (Set.range u ∪ Set.range (fun i : T => Z i))
  have hmem : ∀ i, ∃ x ∈ U, selectedFamily f z T i - L x ∈ J := by
    rintro (i|i)
    · rcases le_or_gt (d i) t with h|h
      · refine ⟨0, U.zero_mem, ?_⟩
        rw [map_zero, sub_zero]
        exact hj (weightBound_mem_freezeIdeal hw (hf i) (weight_mono (hfd i) h))
      rcases le_or_gt (d i) (2*t) with h'|h'
      · let j : {j // t < d j ∧ d j ≤ 2*t} := ⟨i,h,h'⟩
        exact ⟨u j, Submodule.subset_span (Or.inl (Set.mem_range_self j)), hj (hu j)⟩
      · refine ⟨0, U.zero_mem, ?_⟩
        rw [map_zero, sub_zero]
        exact Ideal.subset_span (Set.mem_range.mpr ⟨Sum.inr ⟨i,h'⟩,rfl⟩)
    · exact ⟨Z i, Submodule.subset_span (Or.inr (Set.mem_range_self i)), hj (hZ i)⟩
  have h := geometric_rank_le (hi T hT) (selected_eval hf hz T) g hg L hL U hmem
  unfold U at h
  rw [Fintype.card_sum, ← upTo, hAB T] at h
  have hd := complementary_count d (2*t)
  omega

/-- Theorem 12. Every s-equation selection has a principal open neighbourhood of
the rational solution on which it and the auxiliaries have no other geometric point. -/
theorem local_product_barrier [Fintype K] (hs : 4 ≤ s)
    (hcard : Fintype.card σ = Fintype.card α + s)
    (hN : 2 * (s - 1) * Fintype.card K ^ (s - 2) < N)
    (hw : ∀ j, 0 < w j) (hd : ∀ i, 0 < d i)
    (hf : ∀ i, eval p (f i) = 0) (hz : ∀ i, eval p (z i) = 0)
    (hfd : ∀ i, weightBound w (f i) (d i)) (hzd : ∀ i, weightBound w (z i) 1)
    (hi : ∀ T : Finset (Fin N), T.card = s → isolatesGeometrically p (selectedFamily f z T)) :
    (2 : ℝ) ^ (s - 1) ≤ (∏ i, d i) / (∏ j, w j) := by
  have hq : 0 < Fintype.card K := Fintype.card_pos
  have hpow : 1 ≤ Fintype.card K ^ (s - 2) := Nat.pow_pos hq
  have hsN : s ≤ N := by
    have := Nat.mul_le_mul_left (2 * (s - 1)) hpow
    omega
  obtain ⟨T,_,hT⟩ := Finset.exists_subset_card_eq
    (show s ≤ (Finset.univ : Finset (Fin N)).card by simpa using hsN)
  have hnonneg := nonnegative_gap hcard hw hf hz hfd hzd hT (hi T hT)
  refine product_of_weight_gaps hcard hw hd (fun t _ => hnonneg t) ?_
  intro t ht ht'
  obtain ⟨A,B,v,hA,hB,hv⟩ := rank_at_two_levels hw hf hz hfd hzd hi ht
  have h1 := hnonneg t
  have h2 := hnonneg (2*t)
  have h2t : 1 ≤ 2*t := by linarith
  simp only [weightGap, ite_eq_right (not_le.mpr ht'), ite_eq_left h2t] at h1 h2 ⊢
  let a := upTo w t - upTo d t
  let c := upTo w (2*t) - upTo d (2*t) - s
  have hsize : s + c ≤ B + a := by unfold a c; omega
  have hbound := rank_barrier v hs hN hsize
  have hres : s - 1 ≤ a + c := hbound (by
    intro U hU
    have hu := hv U hU
    unfold c
    omega)
  unfold a c at hres
  omega

end Thresholds
end
