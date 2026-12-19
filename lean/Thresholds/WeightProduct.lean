import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds

/-- Number of entries at most `t`, counting repeated values with multiplicity. -/
noncomputable def weightCount (X : List ℝ) (t : ℝ) : ℕ :=
  X.countP fun x => decide (x ≤ t)

theorem weightCount_append_replicate (X : List ℝ) (a t : ℝ) (m : ℕ) :
    weightCount (X ++ List.replicate m a) t = weightCount X t + if a ≤ t then m else 0 := by
  simp only [weightCount, List.countP_append, List.countP_replicate, decide_eq_true_eq]

private lemma mappedProdPos {X : List ℝ} {f : ℝ → ℝ}
    (hf : ∀ x, 0 < x → 0 < f x) (hX : ∀ x ∈ X, 0 < x) :
    0 < (X.map f).prod := by
  apply List.prod_pos
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact hf x (hX x hx)

/-- Pair the least degree with any weight no larger than it, then erase the pair. -/
private lemma prodOfCounts {W D : List ℝ} {f : ℝ → ℝ}
    (hf : Monotone f) (hp : ∀ x, 0 < x → 0 < f x)
    (hlen : W.length = D.length)
    (hW : ∀ x ∈ W, 0 < x) (hD : ∀ x ∈ D, 0 < x)
    (hc : ∀ t : ℝ, 0 < t → weightCount D t ≤ weightCount W t) :
    (W.map f).prod ≤ (D.map f).prod := by
  generalize hn : D.length = n
  induction n generalizing W D with
  | zero =>
    simp [List.length_eq_zero_iff.mp (hlen.trans hn), List.length_eq_zero_iff.mp hn]
  | succ n ih =>
    have hne : D ≠ [] := by rintro rfl; simp at hn
    let y := D.min hne
    have hy : y ∈ D := List.min_mem hne
    have hcnt : 0 < weightCount D y :=
      List.countP_pos_iff.mpr ⟨y, hy, by simp⟩
    obtain ⟨x, hx, hxy'⟩ := List.countP_pos_iff.mp (hcnt.trans_le (hc y (hD y hy)))
    have hxy : x ≤ y := of_decide_eq_true hxy'
    have hW' : ∀ a ∈ W.erase x, 0 < a := fun a ha => hW a (List.mem_of_mem_erase ha)
    have hD' : ∀ a ∈ D.erase y, 0 < a := fun a ha => hD a (List.mem_of_mem_erase ha)
    have hc' : ∀ t : ℝ, 0 < t → weightCount (D.erase y) t ≤ weightCount (W.erase x) t := by
      intro t ht
      by_cases hyt : y ≤ t
      · have h := hc t ht
        unfold weightCount at h
        rw [(List.perm_cons_erase hy).countP_eq _, (List.perm_cons_erase hx).countP_eq _] at h
        simpa [weightCount, hyt, hxy.trans hyt] using h
      · have hz : weightCount (D.erase y) t = 0 := by
          apply List.countP_eq_zero.mpr
          intro a ha hat
          exact hyt ((List.min_le_of_mem (List.mem_of_mem_erase ha)).trans (of_decide_eq_true hat))
        exact hz.le.trans (Nat.zero_le _)
    have h := ih (W := W.erase x) (D := D.erase y)
      (by rw [List.length_erase_of_mem hx, List.length_erase_of_mem hy, hlen])
      hW' hD' hc' (by rw [List.length_erase_of_mem hy, hn, Nat.succ_sub_one])
    rw [((List.perm_cons_erase hx).map f).prod_eq, ((List.perm_cons_erase hy).map f).prod_eq,
      List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact mul_le_mul (hf hxy) h (mappedProdPos hp hW').le (hp y (hD y hy)).le

private noncomputable def clip (x : ℝ) := min 1 (max (1 / 2) x)

private noncomputable def tailFactor (x : ℝ) := min (4 * x) (max 2 x)

private lemma tailFactor_mono : Monotone tailFactor := by
  intro x y h
  exact min_le_min (by linarith) (max_le_max le_rfl h)

private lemma tailFactor_pos (x : ℝ) (hx : 0 < x) : 0 < tailFactor x :=
  lt_min (by positivity) (lt_max_of_lt_left (by norm_num))

private lemma clip_bounds (x : ℝ) : 1 / 2 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

private lemma clip_le_iff (x t : ℝ) (lo : 1 / 2 ≤ t) (hi : t < 1) :
    clip x ≤ t ↔ x ≤ t := by
  simp only [clip, min_le_iff, max_le_iff, lo, hi.not_ge, true_and, false_or]

/-- The two clamped entries capture the middle range. Their remaining factor is monotone. -/
private lemma factorization (x : ℝ) :
    clip x * clip (x / 2) * tailFactor x = x := by
  have lower (z : ℝ) (hz : z ≤ 1 / 2) : clip z = 1 / 2 := by
    unfold clip
    rw [max_eq_left hz, min_eq_right (by norm_num)]
  have middle (z : ℝ) (hl : 1 / 2 ≤ z) (hu : z ≤ 1) : clip z = z := by
    unfold clip
    rw [max_eq_right hl, min_eq_right hu]
  have upper (z : ℝ) (hz : 1 ≤ z) : clip z = 1 :=
    min_eq_left (hz.trans (le_max_right _ _))
  unfold tailFactor
  rcases le_total x (1 / 2) with hx | hx
  · rw [lower x hx, lower (x / 2) (by linarith), max_eq_left (by linarith),
      min_eq_left (by linarith)]
    ring
  rcases le_total x 1 with hx' | hx'
  · rw [middle x hx hx', lower (x / 2) (by linarith), max_eq_left (by linarith),
      min_eq_right (by linarith)]
    ring
  rcases le_total x 2 with hx'' | hx''
  · rw [upper x hx', middle (x / 2) (by linarith) (by linarith), max_eq_left hx'',
      min_eq_right (by linarith)]
    ring
  · rw [upper x hx', upper (x / 2) (by linarith), max_eq_right hx'', min_eq_right (by linarith)]
    ring

private noncomputable def doubled (X : List ℝ) :=
  X.map clip ++ X.map fun x => clip (x / 2)

private lemma doubled_prod (X : List ℝ) :
    (doubled X).prod * (X.map tailFactor).prod = X.prod := by
  unfold doubled
  rw [List.prod_append, ← List.prod_map_mul, ← List.prod_map_mul]
  simp only [factorization, List.map_id']

private lemma doubled_count (X : List ℝ) (t : ℝ) (lo : 1 / 2 ≤ t) (hi : t < 1) :
    weightCount (doubled X) t = weightCount X t + weightCount X (2 * t) := by
  unfold doubled weightCount
  rw [List.countP_append, List.countP_map, List.countP_map]
  congr 1
  · apply List.countP_congr
    intro x _
    simp only [Function.comp_apply, decide_eq_true_eq, clip_le_iff _ _ lo hi]
  · apply List.countP_congr
    intro x _
    simp only [Function.comp_apply, decide_eq_true_eq, clip_le_iff _ _ lo hi,
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm t 2]

private lemma doubled_bounds (X : List ℝ) :
    ∀ x ∈ doubled X, 1 / 2 ≤ x ∧ x ≤ 1 := by
  intro x hx
  simp only [doubled, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨z, _, rfl⟩ | ⟨z, _, rfl⟩
  · exact clip_bounds z
  · exact clip_bounds (z / 2)

private lemma padded_bounds (X : List ℝ) {a : ℝ} (ha : 1 / 2 ≤ a ∧ a ≤ 1) (m : ℕ) :
    ∀ x ∈ doubled X ++ List.replicate m a, 1 / 2 ≤ x ∧ x ≤ 1 := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact doubled_bounds X x h
  · exact (List.mem_replicate.mp h).2.symm ▸ ha

private lemma middleProd {W D : List ℝ}
    (hlen : W.length = D.length)
    (hW : ∀ x ∈ W, 1 / 2 ≤ x ∧ x ≤ 1) (hD : ∀ x ∈ D, 1 / 2 ≤ x ∧ x ≤ 1)
    (hdom : ∀ t : ℝ, 1 / 2 ≤ t → t < 1 → weightCount D t ≤ weightCount W t) :
    W.prod ≤ D.prod := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  rw [← List.map_id W, ← List.map_id D]
  refine prodOfCounts monotone_id (fun _ hx => hx) hlen
    (fun x hx => hhalf.trans_le (hW x hx).1) (fun x hx => hhalf.trans_le (hD x hx).1) ?_
  intro t _
  by_cases lo : 1 / 2 ≤ t
  · by_cases hi : t < 1
    · exact hdom t lo hi
    · have hfull : weightCount W t = W.length :=
        List.countP_eq_length.mpr fun x hx => decide_eq_true ((hW x hx).2.trans (le_of_not_gt hi))
      rw [hfull, hlen]
      exact List.countP_le_length
  · have hz : weightCount D t = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx hxt
      exact lo ((hD x hx).1.trans (of_decide_eq_true hxt))
    exact hz.le.trans (Nat.zero_le _)

private lemma doubled_gain (m : ℕ) (W D : List ℝ) (hlen : W.length = D.length)
    (hpair : ∀ t : ℝ, 1 / 2 ≤ t → t < 1 →
      weightCount D t + weightCount D (2 * t) + m ≤ weightCount W t + weightCount W (2 * t)) :
    2 ^ m * (doubled W).prod ≤ (doubled D).prod := by
  have h := middleProd
    (W := doubled W ++ List.replicate m 1) (D := doubled D ++ List.replicate m (1 / 2))
    (by simp [doubled, hlen])
    (padded_bounds W (by norm_num) m) (padded_bounds D (by norm_num) m)
  have hprod := h (by
    intro t lo hi
    rw [weightCount_append_replicate, weightCount_append_replicate,
      doubled_count D t lo hi, doubled_count W t lo hi,
      ite_eq_left lo, ite_eq_right hi.not_ge, Nat.add_zero]
    exact hpair t lo hi)
  rw [List.prod_append, List.prod_append, List.prod_replicate, List.prod_replicate, one_pow,
    mul_one, div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)] at hprod
  exact (mul_comm _ _).le.trans hprod

/-- The weighted degree product bound from two counting inequalities. The degree list
already includes the unit degrees of the indexed equations. -/
theorem weightProduct (s : ℕ) (W D : List ℝ)
    (hlen : W.length = D.length)
    (hW : ∀ x ∈ W, 0 < x) (hD : ∀ x ∈ D, 0 < x)
    (hdom : ∀ t : ℝ, 0 < t → weightCount D t ≤ weightCount W t)
    (hpair : ∀ t : ℝ, 1 / 2 ≤ t → t < 1 →
      weightCount D t + weightCount D (2 * t) + (s - 1) ≤ weightCount W t + weightCount W (2 * t)) :
    (2 : ℝ) ^ (s - 1) * W.prod ≤ D.prod := by
  have h₁ := doubled_gain (s - 1) W D hlen hpair
  have h₂ := prodOfCounts tailFactor_mono tailFactor_pos hlen hW hD hdom
  have hpos : 0 < (doubled D).prod := by
    apply List.prod_pos
    intro x hx
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (doubled_bounds D x hx).1
  rw [← doubled_prod W, ← doubled_prod D, ← mul_assoc]
  exact mul_le_mul h₁ h₂ (mappedProdPos tailFactor_pos hW).le hpos.le

/-- Height surplus after counting `s` indexed equations of degree one. Here `A` includes
only the auxiliary degrees. -/
noncomputable def weightSurplus (s : ℕ) (W A : List ℝ) (t : ℝ) : ℤ :=
  (weightCount W t : ℤ) - weightCount A t - if 1 ≤ t then (s : ℤ) else 0

/-- The ratio in Theorem 12, with the two hypotheses on the integer-valued step function. -/
theorem weightProductRatio (s : ℕ) (W A : List ℝ)
    (hlen : W.length = A.length + s)
    (hW : ∀ x ∈ W, 0 < x) (hA : ∀ x ∈ A, 0 < x)
    (hdom : ∀ t : ℝ, 0 < t → 0 ≤ weightSurplus s W A t)
    (hpair : ∀ t : ℝ, 1 / 2 ≤ t → t < 1 →
      (s : ℤ) - 1 ≤ weightSurplus s W A t + weightSurplus s W A (2 * t)) :
    (2 : ℝ) ^ (s - 1) ≤ A.prod / W.prod := by
  let D := A ++ List.replicate s (1 : ℝ)
  have hD : ∀ x ∈ D, 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hA x h
    · rw [(List.mem_replicate.mp h).2]
      exact one_pos
  have heq (t : ℝ) : weightSurplus s W A t = (weightCount W t : ℤ) - weightCount D t := by
    unfold weightSurplus D
    rw [weightCount_append_replicate]
    split <;> omega
  have hd (t : ℝ) (ht : 0 < t) : weightCount D t ≤ weightCount W t := by
    have h := hdom t ht
    rw [heq] at h
    omega
  apply (le_div_iff₀ (List.prod_pos hW)).mpr
  have hprod : D.prod = A.prod := by simp [D]
  rw [← hprod]
  refine weightProduct s W D (by simp [D, hlen]) hW hD hd ?_
  intro t lo hi
  have h := hpair t lo hi
  rw [heq, heq] at h
  have ht := hd t (by linarith)
  have ht' := hd (2 * t) (by linarith)
  omega

end Thresholds
