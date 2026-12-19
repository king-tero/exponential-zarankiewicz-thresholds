import Thresholds.Experiment
import Mathlib.Data.Set.Card.Arithmetic

/-! Extraction and simultaneous deletion of minimal dependencies in Lemma 10. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Clean

open Module

variable {K A : Type*} [Field K] {l n : ℕ}

private theorem row_relation (H : Functions K A) (t : Fin l → A) (a : Fin l → K) :
    (∑ i, a i • functional H (t i)) = 0 ↔ ∀ r ∈ rows H t, ∑ i, a i * r i = 0 := by
  constructor
  · rintro h _ ⟨f, hf, rfl⟩
    have he := LinearMap.congr_fun h ⟨f, hf⟩
    rw [LinearMap.sum_apply] at he
    exact he
  · intro h
    apply LinearMap.ext
    intro f
    rw [LinearMap.sum_apply]
    exact h _ ⟨f.val, f.property, rfl⟩

/-- Evaluation is onto if and only if the corresponding evaluation functionals
are independent. No finiteness assumption on the field or the ambient set is needed. -/
theorem rows_top_iff (H : Functions K A) {l : ℕ} (t : Fin l → A) :
    rows H t = ⊤ ↔ LinearIndependent K (fun i ↦ functional H (t i)) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro ht a ha i
    have h := (row_relation H t a).mp ha (Pi.single i 1) (by rw [ht]; exact Submodule.mem_top)
    simpa [Pi.single_apply] using h
  · intro h
    apply top_unique
    intro r _
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (rows H t) r).mp
    intro φ hφ
    let b := Pi.basisFun K (Fin l)
    have hrel : ∀ x ∈ rows H t, ∑ i, φ (b i) * x i = 0 := by
      intro x hx
      have he := (congrArg φ (b.sum_repr x)).trans ((Submodule.mem_dualAnnihilator φ).mp hφ x hx)
      simpa [b, map_sum, mul_comm] using he
    have hz : φ = 0 := b.ext (h (fun i ↦ φ (b i)) ((row_relation H t _).mpr hrel))
    rw [hz, LinearMap.zero_apply]

private theorem rank_of_projection (H : Functions K A) (t : Fin l → A) (e : Fin n → Fin l)
    (he : rows H (t ∘ e) = ⊤) : n ≤ finrank K (rows H t) := by
  have hle : rows H (t ∘ e) ≤ (rows H t).map (pull K e).toLinearMap := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨(pull K t) f, ⟨f, hf, rfl⟩, rfl⟩
  have h := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  rwa [he, finrank_top, finrank_pi, Fintype.card_fin] at h

/-- If deleting any one column restores independence, every coefficient of a
nontrivial relation is nonzero. Dividing by its first coefficient gives a circuit. -/
theorem circuit_of_minimal (H : Functions K A) (t : Fin (n + 1) → A)
    (ht : Function.Injective t) (hbad : ¬ LinearIndependent K (fun i ↦ functional H (t i)))
    (hdel : ∀ i : Fin (n + 1), rows H (t ∘ i.succAbove) = ⊤) :
    ∃ a, Circuit H a t := by
  obtain ⟨a, ha, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hbad
  have hall (i : Fin (n + 1)) : a i ≠ 0 := by
    intro hi
    have hsum := ha
    rw [Fin.sum_univ_succAbove _ i, hi, zero_smul, zero_add] at hsum
    have hli := (rows_top_iff H _).mp (hdel i)
    have hzero := Fintype.linearIndependent_iff.mp hli (a ∘ i.succAbove) hsum
    by_cases hki : k = i
    · exact hk (hki ▸ hi)
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hki
      exact hk (hj ▸ hzero j)
  refine ⟨fun i ↦ (a 0)⁻¹ * a i, ht, ⟨fun i ↦ mul_ne_zero (inv_ne_zero (hall 0)) (hall i), ?_⟩,
    Nat.add_le_add_right (rank_of_projection H t _ (hdel 0)) 1, ?_⟩
  · intro i hi
    have hi' : i = 0 := Fin.ext hi
    rw [hi']
    exact inv_mul_cancel₀ (hall 0)
  · intro r hr
    simp only [mul_assoc, ← Finset.mul_sum, (row_relation H t a).mp ha r hr, mul_zero]

/-- A shortest dependent tuple has length at least four and is a circuit. -/
theorem circuit_of_not_independent (H : Functions K A) {s : ℕ}
    (h3 : ∀ n : ℕ, n ≤ 3 → ∀ t : Fin n → A, Function.Injective t → rows H t = ⊤)
    {Y : Set A} (hbad : ¬ Independent H s Y) :
    ∃ l ∈ Finset.Icc 4 s, (∀ n < l, Independent H n Y) ∧ (badTuples H Y l).Nonempty := by
  classical
  let fails (l : ℕ) := l ≤ s ∧ ∃ t : Fin l → A, Function.Injective t ∧
    (∀ i, t i ∈ Y) ∧ ¬ LinearIndependent K (fun i ↦ functional H (t i))
  have hex : ∃ l, fails l := by
    unfold Independent at hbad
    push Not at hbad
    exact hbad
  obtain ⟨l, hl, hmin⟩ : ∃ l, fails l ∧ ∀ n < l, ¬ fails n :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h ↦ Nat.find_min hex h⟩
  obtain ⟨hls, t, ht, hY, hdep⟩ := hl
  have hl₄ : 4 ≤ l := by
    by_contra! hsmall
    exact hdep ((rows_top_iff H t).mp (h3 l (by omega) t ht))
  refine ⟨l, Finset.mem_Icc.mpr ⟨hl₄, hls⟩, ?_, ?_⟩
  · intro n hn m hm u hu huY
    by_contra h
    exact hmin m (hm.trans_lt hn) ⟨(hm.trans hn.le).trans hls, u, hu, huY, h⟩
  cases l with
  | zero => omega
  | succ n =>
    refine ⟨t, circuit_of_minimal H t ht hdep ?_, hY⟩
    intro i
    apply (rows_top_iff H _).mpr
    by_contra h
    exact hmin n (Nat.lt_succ_self n)
      ⟨by omega, t ∘ i.succAbove, ht.comp Fin.succAbove_right_injective,
        fun j ↦ hY (i.succAbove j), h⟩

/-- Delete the first point of every bad ordered tuple, all at once. Counting
ordered tuples overestimates the number of distinct deleted points. -/
theorem delete_circuits [Fintype A] (H : Functions K A) (s : ℕ)
    (h3 : ∀ n : ℕ, n ≤ 3 → ∀ t : Fin n → A, Function.Injective t → rows H t = ⊤)
    (Y : Set A) :
    ∃ Z ⊆ Y, Independent H s Z ∧ (Y.ncard : ℝ) ≤ Z.ncard +
      ∑ l ∈ Finset.Icc 4 s, ((badTuples H Y l).ncard : ℝ) := by
  let cut (l : ℕ) : Set A :=
    if hl : 0 < l then (fun t : Fin l → A ↦ t ⟨0, hl⟩) '' badTuples H Y l else ∅
  let D := ⋃ l ∈ Finset.Icc 4 s, cut l
  refine ⟨Y \ D, Set.sdiff_subset, ?_, ?_⟩
  · by_contra hbad
    obtain ⟨l, hl, _, t, hc, ht⟩ := circuit_of_not_independent H h3 hbad
    have hp : 0 < l := lt_of_lt_of_le (by decide) (Finset.mem_Icc.mp hl).1
    have hm : t ∈ badTuples H Y l := ⟨hc, fun i ↦ (ht i).1⟩
    apply (ht ⟨0, hp⟩).2
    refine Set.mem_iUnion₂.mpr ⟨l, hl, ?_⟩
    unfold cut
    rw [dite_eq_left hp]
    exact ⟨t, hm, rfl⟩
  · have hc : D.ncard ≤ ∑ l ∈ Finset.Icc 4 s, (badTuples H Y l).ncard := by
      apply (Finset.set_ncard_biUnion_le _ cut).trans
      apply Finset.sum_le_sum
      intro l hl
      have hp : 0 < l := lt_of_lt_of_le (by decide) (Finset.mem_Icc.mp hl).1
      unfold cut
      rw [dite_eq_left hp]
      exact Set.ncard_image_le
    have h := (Set.ncard_le_ncard_sdiff_add_ncard Y D).trans (Nat.add_le_add_left hc _)
    exact_mod_cast h

end Thresholds.Clean
