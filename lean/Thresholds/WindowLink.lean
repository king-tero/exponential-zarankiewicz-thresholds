import Thresholds.WindowPerm
import Thresholds.MultiInduction

/-! Transfer a two-part bound through matched middle parts by taking links. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi

theorem middle_bound {n a t r : ℕ} {C : ℝ} (hC : 0 ≤ C) (ht : 0 < t)
    (u s : Fin (r+1) → ℕ) (hs : ∀ i, 0 < s i) (hm : tail u = tail s)
    (hg : ∀ H : App.Host n, count (box ![s 0] t) H = 0 →
      (count (box ![u 0] a) H : ℝ) ≤ C * (n : ℝ)^a)
    (H : App.Host n) (hz : count (box s t) H = 0) :
    (count (box u a) H : ℝ) ≤ C * (n : ℝ)^volume (tail u) a := by
  induction r generalizing H with
  | zero =>
    have hsingle (v : Fin 1 → ℕ) : ![v 0] = v := by
      funext i
      rw [Fin.fin_one_eq_zero i, Matrix.cons_val_zero]
    rw [hsingle s, hsingle u] at hg
    simpa [volume] using hg H hz
  | succ r ih =>
    let σ := Equiv.swap (0 : Fin (r+1+1)) (Fin.succ 0)
    have hfirst (v : Fin (r+1+1) → ℕ) : (v ∘ σ) 0 = tail v 0 :=
      congrArg v (Equiv.swap_apply_left _ _)
    have hhead (v : Fin (r+1+1) → ℕ) : tail (v ∘ σ) 0 = v 0 :=
      congrArg v (Equiv.swap_apply_right _ _)
    have htail (v : Fin (r+1+1) → ℕ) : tail (tail (v ∘ σ)) = tail (tail v) := by
      funext i
      exact congrArg v (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i.succ)
        (fun he => Fin.succ_ne_zero i (Fin.succ_inj.mp he)))
    have hs' : ∀ i, 0 < tail (s ∘ σ) i := fun i => hs (σ i.succ)
    have hi := ih (tail (u ∘ σ)) (tail (s ∘ σ)) hs'
      (by rw [htail, htail, hm]) (by rw [hhead, hhead]; exact hg)
    rw [htail] at hi
    rw [← count_perm s t H σ, peel, hfirst, ← hm] at hz
    rw [← count_perm u a H σ, peel, hfirst, volume_step (u := tail u)]
    refine (Nat.cast_le.mpr (link_count _ _ _)).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun g : Fin (tail u 0) ↪ Fin n =>
      fun _ => hi (link H g) (link_zero (box_covers hs' ht) hz g))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, pow_add, ← mul_assoc C, mul_comm (C * _)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow _ _)
      (by positivity)

end Thresholds.Multi
