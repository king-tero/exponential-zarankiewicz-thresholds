import Thresholds.HardDefs

/-! A lower bound on the weighted size of independent sets in a sparse induced graph. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Hard

open Finset Classical

variable {X : Type*} [DecidableEq X] (G : SimpleGraph X) (U : Finset X) {a : ℝ}

private def available (x : X) (I : Finset X) : Prop :=
  x ∉ I ∧ ∀ y ∈ I, ¬ G.Adj x y

/-- Inserting x multiplies the weight by a. Erasing x is the inverse. -/
private theorem insertion {x : X} (hx : x ∈ U) :
    load G U a x = a * ∑ I ∈ (family G U).filter (available G x), a^I.card := by
  rw [load, ← sum_filter, mul_sum]
  symm
  refine sum_bij (fun I _ => insert x I) ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨hi, _, hn⟩ := mem_filter.mp hI
    obtain ⟨hs, ht⟩ := (mem_family G).mp hi
    refine mem_filter.mpr ⟨(mem_family G).mpr ⟨insert_subset hx hs, ?_⟩, mem_insert_self _ _⟩
    intro y hy z hz
    rcases mem_insert.mp hy with rfl | hy₁ <;> rcases mem_insert.mp hz with rfl | hz₁
    · exact G.irrefl
    · exact hn _ hz₁
    · exact fun h => hn _ hy₁ h.symm
    · exact ht _ hy₁ _ hz₁
  · intro I hI J hJ h
    simpa only [erase_insert (mem_filter.mp hI).2.1, erase_insert (mem_filter.mp hJ).2.1]
      using congrArg (fun V : Finset X => V.erase x) h
  · intro J hJ
    obtain ⟨hj, hmem⟩ := mem_filter.mp hJ
    obtain ⟨hs, ht⟩ := (mem_family G).mp hj
    refine ⟨J.erase x, mem_filter.mpr ⟨(mem_family G).mpr
      ⟨(erase_subset _ _).trans hs, ?_⟩, notMem_erase _ _, ?_⟩, insert_erase hmem⟩
    · exact fun y hy z hz => ht y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)
    · exact fun y hy => ht x hmem y (mem_of_mem_erase hy)
  · intro I hI
    rw [card_insert_of_notMem (mem_filter.mp hI).2.1, pow_succ']

private theorem load_upper (ha : 0 < a) {x : X} (hx : x ∈ U) :
    load G U a x ≤ a * Z G U a := by
  rw [insertion G U hx]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)) ha.le

private theorem blocked (ha : 0 < a) (x : X) :
    Z G U a ≤ (∑ I ∈ (family G U).filter (available G x), a^I.card) +
      load G U a x + ∑ y ∈ neigh G U x, load G U a y := by
  rw [Z, sum_filter, load]
  simp only [load]
  rw [sum_comm (s := neigh G U x), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun I hI => ?_
  have hw (y : X) (_ : y ∈ neigh G U x) : 0 ≤ if y ∈ I then a^I.card else 0 := by
    split <;> positivity
  have hn := sum_nonneg hw
  by_cases hx : x ∈ I
  · rw [ite_eq_left hx]
    split <;> linarith [pow_nonneg ha.le I.card]
  rw [ite_eq_right hx, add_zero]
  by_cases h : available G x I
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right hn
  rw [ite_eq_right h, zero_add]
  have hex : ¬ ∀ y ∈ I, ¬ G.Adj x y := fun he => h ⟨hx, he⟩
  push Not at hex
  obtain ⟨y, hy, hadj⟩ := hex
  have hy' := (mem_neigh G).mpr ⟨((mem_family G).mp hI).1 hy, hadj⟩
  simpa only [ite_eq_left hy] using single_le_sum hw hy'

private theorem per_vertex (ha : 0 < a) {x : X} (hx : x ∈ U) :
    a * Z G U a ≤ (1+a) * load G U a x + a^2 * Z G U a * (neigh G U x).card := by
  have hnb : ∑ y ∈ neigh G U x, load G U a y ≤ (neigh G U x).card * (a * Z G U a) :=
    (sum_le_card_nsmul _ _ _ (fun y hy => load_upper G U ha ((mem_neigh G).mp hy).1)).trans_eq
      (nsmul_eq_mul _ _)
  have h := (blocked G U ha x).trans (add_le_add le_rfl hnb)
  refine (mul_le_mul_of_nonneg_left h ha.le).trans_eq ?_
  rw [insertion G U hx]
  ring

theorem sparse_mass (ha : 0 < a) (hu : a ≤ 1) (h : 2*a*volume G U ≤ U.card) :
    a * (U.card : ℝ) * Z G U a ≤ 4 * total G U a := by
  have hs := sum_le_sum fun x hx => per_vertex G U ha (x := x) hx
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  have hZ : 0 ≤ Z G U a := sum_nonneg fun _ _ => by positivity
  have ht : 0 ≤ total G U a := by
    unfold total load
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity
  have hv := mul_le_mul_of_nonneg_right h (mul_nonneg ha.le hZ)
  have hh := mul_le_mul_of_nonneg_right hu ht
  unfold total volume at *
  linarith only [hs, hv, hh]

end Thresholds.Hard
