import Thresholds.WindowHit
import Thresholds.WindowLow
import Thresholds.WindowRows

/-! Control the excess over the truncated contribution of all-low tuples. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window

open scoped Classical

theorem pure_le {X Y : Type*} [Fintype X] [Fintype Y] {a : ℕ}
    (ha : 1 ≤ a) (A : X → Y → Prop) (V : Set Y) (s : ℕ) (g : Fin a ↪ Y) :
    pure A V s g ≤ low A V g := by
  by_cases h : ∀ i, g i ∈ Vᶜ
  · have h' : ¬ ∀ i, g i ∈ V := fun hv => h ⟨0, ha⟩ (hv ⟨0, ha⟩)
    rw [pure, ite_eq_left h, low, ite_eq_right h']
    exact min_le_left _ _
  · rw [pure, ite_eq_right h]
    exact Nat.zero_le _

variable {X Y : Type*} [Fintype X] [Fintype Y] {a s t : ℕ} {A : X → Y → Prop}

theorem low_difference (ha : 1 ≤ a) (hs : 1 ≤ s) (h : sparse A s t) (U : Set X) (V : Set Y) :
    ∑ g : Fin a ↪ Y, (low A V g - pure A V s g : ℕ) ≤
      cost A a Uᶜ Vᶜ + cost A a U V + U.ncard^s * t^a := by
  refine le_trans ?_ (Nat.add_le_add
    (Nat.add_le_add (marked_bound ha A Uᶜ Vᶜ) (marked_bound ha A U V)) (row_moment h U a))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  by_cases hall : ∀ i, g i ∈ V
  · rw [low, ite_eq_left hall, Nat.zero_sub]
    exact Nat.zero_le _
  have hout : ∃ i, g i ∈ Vᶜ := not_forall.mp hall
  rw [low, ite_eq_right hall, ite_eq_left hout]
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (common A g) U
  rw [Set.sdiff_eq] at hsplit
  by_cases hin : ∃ i, g i ∈ V
  · rw [ite_eq_left hin]
    omega
  · have hp : ∀ i, g i ∈ Vᶜ := not_exists.mp hin
    rw [ite_eq_right hin, pure, ite_eq_left hp]
    have he := excess (common A g ∩ U).ncard hs
    omega

end Thresholds.Window
