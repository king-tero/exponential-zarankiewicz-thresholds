import Thresholds.HardDefs
import Thresholds.HardWeights
import Thresholds.HardMass
import Thresholds.HardPartition

/-! Local occupancy bound after conditioning on the stable set outside the
closed neighbourhood of a vertex. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Hard

variable {X : Type*} [DecidableEq X] (G : SimpleGraph X)
  {Y U W N : Finset X} {x : X} {a b D : ℝ}

private theorem star_numeric (ha : 0 < a) (hu : a ≤ 1) (hb : 0 < b) (hD : 0 < D)
    (hd : 2*b*Real.exp b ≤ a*D) (hm : a * (U.card : ℝ) * Z G U a ≤ 4 * total G U a) :
    b * (a + Z G U a) ≤ 8 * (D * a + total G U a) := by
  obtain ⟨hl, hr⟩ := Z_bounds G U ha
  have h1 := mul_le_mul_of_nonneg_left (hu.trans hl) hb.le
  have h2 := mul_nonneg hD.le ha.le
  rcases le_total b (a * U.card) with h | h
  · have h3 := (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl)).trans hm
    linarith only [h1, h2, h3]
  · have h3 := mul_le_mul_of_nonneg_left (hr.trans (Real.exp_le_exp.mpr h)) hb.le
    have h4 : 0 ≤ total G U a :=
      Finset.sum_nonneg fun y _ => load_nonneg G U ha y
    linarith only [h1, h2, h3, h4, hd]

/-- A stable set containing the centre of a closed neighbourhood contains no other vertex. -/
private theorem star_family (h : ∀ y ∈ U, G.Adj x y) :
    family G (insert x U) = insert {x} (family G U) := by
  ext I
  rw [Finset.mem_insert, mem_family, mem_family]
  constructor
  · rintro ⟨hI, hs⟩
    by_cases hx : x ∈ I
    · left
      refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hx)
      intro y hy
      refine Finset.mem_singleton.mpr ((Finset.mem_insert.mp (hI hy)).resolve_right ?_)
      exact fun hu => hs x hx y hy (h y hu)
    · refine Or.inr ⟨?_, hs⟩
      intro y hy
      exact (Finset.mem_insert.mp (hI hy)).resolve_left (fun e => hx (e ▸ hy))
  · rintro (rfl | ⟨hI, hs⟩)
    · refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), ?_⟩
      simp [stable]
    · exact ⟨hI.trans (Finset.subset_insert _ _), hs⟩

private theorem load_outside (hx : x ∉ U) : load G U a x = 0 := by
  apply Finset.sum_eq_zero
  intro I hI
  exact ite_eq_right (fun hi => hx (((mem_family G).mp hI).1 hi))

private theorem star_bound (hN : ∀ y ∈ N, G.Adj x y) (hU : U ⊆ N)
    (ha : 0 < a) (hu : a ≤ 1) (hb : 0 < b) (hD : 0 < D)
    (hd : 2*b*Real.exp b ≤ a*D) (hm : a * (U.card : ℝ) * Z G U a ≤ 4 * total G U a) :
    b * Z G (insert x U) a ≤
      8 * (D * load G (insert x U) a x + ∑ y ∈ N, load G (insert x U) a y) := by
  have hx : x ∉ U := fun hx => G.irrefl (hN x (hU hx))
  have hI : {x} ∉ family G U :=
    fun h => hx (Finset.singleton_subset_iff.mp ((mem_family G).mp h).1)
  have he := star_family G (fun y hy => hN y (hU hy))
  have hz : Z G (insert x U) a = a + Z G U a := by
    rw [Z, he, Finset.sum_insert hI, Finset.card_singleton, pow_one]
    rfl
  have hl (y : X) : load G (insert x U) a y =
      (if y = x then a else 0) + load G U a y := by
    simp only [load, he, Finset.sum_insert hI, Finset.mem_singleton, Finset.card_singleton, pow_one]
  have ht : (∑ y ∈ N, load G (insert x U) a y) = total G U a := by
    refine (Finset.sum_congr rfl (g := fun y => load G U a y) ?_).trans ?_
    · intro y hy
      rw [hl, ite_eq_right (hN y hy).ne', zero_add]
    · exact (Finset.sum_subset hU (fun _ _ hy => load_outside G hy)).symm
  rw [hz, ht, hl, ite_eq_left rfl, load_outside G hx, add_zero]
  exact star_numeric G ha hu hb hD hd hm

/-- Statistics supported on `W` factor after fixing the outside set `J`. -/
private theorem weighted_split (hW : W ⊆ Y) (a : ℝ) (f : Finset X → ℝ)
    (hf : ∀ J ⊆ Y \ W, ∀ B : Finset X, f (J ∪ B) = f B) :
    (∑ I ∈ family G Y, a^I.card * f I) =
      ∑ J ∈ family G (Y \ W), a^J.card * ∑ B ∈ family G (free G W J), a^B.card * f B := by
  classical
  rw [sum_split G hW]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hJW := ((mem_family G).mp hJ).1
  have hdis := (Finset.subset_sdiff.mp hJW).2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBW : B ⊆ W := ((mem_family G).mp hB).1.trans (Finset.filter_subset _ _)
  rw [Finset.card_union_of_disjoint (hdis.mono_right hBW), pow_add, mul_assoc, hf J hJW]

private theorem split_load (hW : W ⊆ Y) (a : ℝ) (hx : x ∈ W) :
    load G Y a x = ∑ J ∈ family G (Y \ W), a^J.card * load G (free G W J) a x := by
  have hf (J : Finset X) (hJ : J ⊆ Y \ W) (B : Finset X) :
      (if x ∈ J ∪ B then (1 : ℝ) else 0) = if x ∈ B then 1 else 0 := by
    have hn : x ∉ J := fun h => (Finset.mem_sdiff.mp (hJ h)).2 hx
    simp only [Finset.mem_union, hn, false_or]
  simpa only [load, mul_ite, mul_one, mul_zero] using
    weighted_split G hW a (fun I => if x ∈ I then 1 else 0) hf

theorem local_bound (hx : x ∈ Y) (ha : 0 < a) (hu : a ≤ 1) (hb : 0 < b) (hD : 0 < D)
    (hd : 2*b*Real.exp b ≤ a*D) (hs : ∀ U ⊆ neigh G Y x, 2*a*volume G U ≤ U.card) :
    b * Z G Y a ≤ 8 * (D * load G Y a x + ∑ y ∈ neigh G Y x, load G Y a y) := by
  classical
  let N := neigh G Y x
  let W := insert x N
  have hW : W ⊆ Y := Finset.insert_subset hx (Finset.filter_subset _ _)
  have hz : Z G Y a = ∑ J ∈ family G (Y \ W), a^J.card * Z G (free G W J) a := by
    simpa only [Z, mul_one] using weighted_split G hW a (fun _ => 1) (by intros; rfl)
  have hn : (∑ y ∈ N, load G Y a y) = ∑ J ∈ family G (Y \ W),
      a^J.card * ∑ y ∈ N, load G (free G W J) a y := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := family G (Y \ W))]
    exact Finset.sum_congr rfl fun y hy => split_load G hW a (Finset.mem_insert_of_mem hy)
  rw [hz, hn, split_load G hW a (Finset.mem_insert_self x N), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun J hJ => ?_
  have hj : free G W J = insert x (free G N J) := split_at G hx hJ
  rw [hj]
  have hU : free G N J ⊆ N := Finset.filter_subset _ _
  have hstar := star_bound G (fun _ hy => ((mem_neigh G).mp hy).2) hU ha hu hb hD hd
    (sparse_mass G _ ha hu (hs _ hU))
  convert! mul_le_mul_of_nonneg_left hstar (pow_nonneg ha.le J.card) using 1 <;> ring

end Thresholds.Hard
