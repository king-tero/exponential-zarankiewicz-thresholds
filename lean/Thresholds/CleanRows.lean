import Thresholds.Experiment

/-! Coordinate interpolation and the flag attached to a full-support circuit. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Clean
open Module

variable {K : Type*} [Field K] {l L B : ℕ} {H C : Functions K (Point K L B)}

private theorem first_contains_one (t : Fin l → Point K L B) :
    (1 : Fin l → K) ∈ rows (first K L B) t :=
  ⟨1, Submodule.subset_span (Set.mem_insert _ _), rfl⟩

private theorem first_le_all (t : Fin l → Point K L B) :
    rows (first K L B) t ≤ rows (allRows K L B) t :=
  Submodule.map_mono le_sup_left

private theorem first_dim (t : Fin l → Point K L B) :
    finrank K (rows (first K L B) t) ≤ L + 1 := by
  rw [rows, first, ← Fin.range_cons, Submodule.map_span, ← Set.range_comp]
  exact (finrank_range_le_card _).trans (Fintype.card_fin _).le

private theorem mixed_le (h : Spaces H C) (t : Fin l → Point K L B) :
    rows (first K L B) t * rows (allRows K L B) t ≤ rows C t := by
  unfold rows
  rw [← Submodule.map_mul]
  exact Submodule.map_mono h.mixed

private theorem quad_le (h : Spaces H C) (t : Fin l → Point K L B) :
    rows (allRows K L B) t * rows (allRows K L B) t ≤ rows H t := by
  unfold rows
  rw [← Submodule.map_mul]
  exact Submodule.map_mono h.quad

private theorem orth_of_relation {a : Fin l → K} {t : Fin l → Point K L B}
    (ht : Circuit H a t) {P Q : Flag.Space K l} (hp : P * Q ≤ rows H t) :
    P ≤ Flag.orth a Q := by
  intro x hx
  apply Flag.mem_orth.mpr
  intro y hy
  simpa only [Flag.dot, Pi.mul_apply, mul_assoc] using
    ht.2.2.2 (x * y) (hp (Submodule.mul_mem_mul hx hy))

theorem circuit_flag (h : Spaces H C) {a : Fin l → K} {t : Fin l → Point K L B}
    (ht : Circuit H a t) :
    let U := rows (first K L B) t
    let V := rows (allRows K L B) t
    Flag.IsFlag a U V ∧ finrank K U ≤ L + 1 ∧ U * V ≤ rows C t := by
  refine ⟨⟨first_contains_one t, first_le_all t, orth_of_relation ht (quad_le h t),
    orth_of_relation ht ?_⟩, first_dim t, mixed_le h t⟩
  unfold rows
  rw [← Submodule.map_mul, ← Submodule.map_mul]
  exact Submodule.map_mono h.cube

theorem circuit_dims (h : Spaces H C) (hl : 4 ≤ l) {a : Fin l → K}
    {t : Fin l → Point K L B} (ht : Circuit H a t) :
    dims t a ∈ dimensionTriples l L := by
  obtain ⟨hf, hkL, _⟩ := circuit_flag h ht
  obtain ⟨hk, hkc, hc, hδ, hδc⟩ := Flag.flag_dims ht.2.1.1 hf (by omega)
  simp only [dims, dimensionTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

private theorem coordinate_separator {t : Fin l → Point K L B} (ht : Function.Injective t)
    {i j : Fin l} (hij : i ≠ j) : ∃ x ∈ rows (allRows K L B) t, x i ≠ x j := by
  by_cases h : (t i).1 = (t j).1
  · have hn : (t i).2 ≠ (t j).2 := fun he => hij (ht (Prod.ext h he))
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hn
    exact ⟨fun s => (t s).2 b,
      ⟨fun p => p.2 b, Submodule.mem_sup_right (Submodule.subset_span ⟨b, rfl⟩), rfl⟩, hb⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp h
    exact ⟨fun s => (t s).1 b,
      ⟨fun p => p.1 b, Submodule.mem_sup_left (Submodule.subset_span
        (Set.mem_insert_of_mem _ ⟨b, rfl⟩)), rfl⟩, hb⟩

/-- An affine row equal to one at i and zero on at most one other point. -/
private theorem isolate {t : Fin l → Point K L B} (ht : Function.Injective t)
    (i : Fin l) (S : Finset (Fin l)) (hi : i ∉ S) (hs : S.card ≤ 1) :
    ∃ f ∈ rows (allRows K L B) t, f i = 1 ∧ ∀ j ∈ S, f j = 0 := by
  have hone := first_le_all t (first_contains_one t)
  rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · exact ⟨1, hone, rfl, by simp⟩
  obtain ⟨x, hx, hne⟩ := coordinate_separator ht (show i ≠ j from fun he => hi (he ▸ hj))
  let V := rows (allRows K L B) t
  refine ⟨(x i - x j)⁻¹ • (x - x j • 1), V.smul_mem _ (V.sub_mem hx (V.smul_mem _ hone)), ?_, ?_⟩
  · simp [sub_ne_zero.mpr hne]
  · intro b hb
    rw [Finset.card_le_one.mp hs b hb j hj]
    simp

private theorem eq_top_of_interpolation (M : Flag.Space K l)
    (h : ∀ i, ∃ f ∈ M, f i = 1 ∧ ∀ j ∈ Finset.univ.erase i, f j = 0) : M = ⊤ := by
  choose f hf h1 h0 using h
  apply Submodule.eq_top_iff'.mpr
  intro x
  have he : (∑ i, x i • f i) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [h1]
    · intro i _ hij
      simp [h0 i j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)]
    · simp
  rw [← he]
  exact M.sum_mem fun i _ => M.smul_mem _ (hf i)

theorem rows_two (h : Spaces H C) (n : ℕ) (hn : n ≤ 2)
    (t : Fin n → Point K L B) (ht : Function.Injective t) : rows C t = ⊤ := by
  apply eq_top_of_interpolation
  intro i
  obtain ⟨x, hx, hi, hz⟩ := isolate ht i (Finset.univ.erase i) (by simp) (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega)
  refine ⟨x, ?_, hi, hz⟩
  simpa using mixed_le h t (Submodule.mul_mem_mul (first_contains_one t) hx)

theorem rows_three (h : Spaces H C) (n : ℕ) (hn : n ≤ 3)
    (t : Fin n → Point K L B) (ht : Function.Injective t) : rows H t = ⊤ := by
  apply eq_top_of_interpolation
  intro i
  let S := Finset.univ.erase i
  have hone := first_le_all t (first_contains_one t)
  rcases S.eq_empty_or_nonempty with hS | ⟨j, hj⟩
  · refine ⟨1 * 1, quad_le h t (Submodule.mul_mem_mul hone hone), by simp, ?_⟩
    change ∀ j ∈ S, _
    simp [hS]
  have hj' : j ≠ i := (Finset.mem_erase.mp hj).1
  obtain ⟨x, hx, hxi, hxj⟩ := isolate ht i {j} (by simp [hj'.symm]) (by simp)
  obtain ⟨y, hy, hyi, hyr⟩ := isolate ht i (S.erase j) (by simp [S]) (by
    rw [Finset.card_erase_of_mem hj]
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega)
  refine ⟨x * y, quad_le h t (Submodule.mul_mem_mul hx hy), by simp [hxi, hyi], ?_⟩
  intro b hb
  by_cases he : b = j
  · simp [he, hxj j (by simp)]
  · simp [hyr b (Finset.mem_erase.mpr ⟨he, hb⟩)]

end Thresholds.Clean
end
