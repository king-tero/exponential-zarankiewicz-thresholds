import Thresholds.LocalDensity
import Thresholds.SidedPinned
import Thresholds.SidedNumber

/-! Theorem 1 and Corollary 7 with counts of completions through a fixed row. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Sided

open Real Classical

variable {m n s t : ℕ}

theorem sum_rows {X : Type*} [Fintype X] {A : X → Fin n → Prop} {b : ℝ}
    (hb : ∀ i, b ≤ ({j | A i j}.ncard:ℝ)) :
    Fintype.card X * b ≤ ((∑ i, {j | A i j}.ncard : ℕ):ℝ) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_sum] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

theorem pinned_all (s m : ℕ) :
    pinned (Set.univ : Set (Fin s ↪ Fin m)) (m^(s-1)) := by
  intro i x
  simpa only [Set.mem_univ, true_and] using fix_card i x

theorem local_z {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ {m n s t h : ℕ} {a : ℝ}, 1 ≤ n → 2 ≤ s → 1 ≤ a →
      (m:ℝ)^(s-1) ≤ (n:ℝ)^(a*s) → X ≤ (n:ℝ)^(1/(s:ℝ)) →
      (h:ℝ) ≤ (n:ℝ)^(1/(s:ℝ)) → h^s * sidedWidth a s < t →
      (1-ε) * h * m * (n:ℝ)^(1-1/(s:ℝ)) ≤ (z m n s t:ℝ) := by
  obtain ⟨X,hX⟩ := local_uniform he
  refine ⟨X,?_⟩
  intro m n s t h a hn hs ha hm hx hh ht
  obtain ⟨A,hA,hE⟩ := hX hn hs ha (pinned_all s m) (by rwa [Nat.cast_pow]) hx
    (fun _ => h) (fun _ => hh) (t := t) (fun _ _ => by simpa using ht)
  refine le_trans ?_ (Nat.cast_le.mpr (le_z (s := s) (t := t) (A := A)
    (fun r => hA r (Set.mem_univ _))))
  have hsum := sum_rows (A := A) hE
  rw [Fintype.card_fin] at hsum
  exact le_trans (le_of_eq (by ring)) hsum

variable {I : Type} {u v : I → ℕ}

/-- A transversal edge of the base is a tuple, and the last part contains the apices. -/
def avoids_partite (H : Tuple v → Fin n → Prop) (F : Fin s ↪ Tuple u) (t : ℕ) : Prop :=
  ∀ (f : ∀ i, Fin (u i) ↪ Fin (v i)) (c : Fin t ↪ Fin n),
    ¬ ∀ i j, H (tupleMap f (F i)) (c j)

def partite_edges [Fintype I] (H : Tuple v → Fin n → Prop) : ℕ :=
  ∑ x, {y | H x y}.ncard

theorem partite_local {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ {I : Type} [Fintype I] {u v : I → ℕ} {n s t h : ℕ} {a : ℝ},
      1 ≤ n → 2 ≤ s → 1 ≤ a →
      (((∏ i, v i^(u i-1) : ℕ):ℝ) ≤ (n:ℝ)^(a*s) ∨
        ((∏ i, v i^u i : ℕ):ℝ) ≤ (n:ℝ)^(a*s)) →
      X ≤ (n:ℝ)^(1/(s:ℝ)) → (h:ℝ) ≤ (n:ℝ)^(1/(s:ℝ)) →
      h^s * sidedWidth a s < t → ∀ F : Fin s ↪ Tuple u,
      ∃ H : Tuple v → Fin n → Prop, avoids_partite H F t ∧
        (∀ x, (1-ε) * h * (n:ℝ)^(1-1/(s:ℝ)) ≤ ({y | H x y}.ncard:ℝ)) ∧
        (1-ε) * h * (∏ i, v i:ℕ) * (n:ℝ)^(1-1/(s:ℝ)) ≤ (partite_edges H:ℝ) := by
  obtain ⟨X,hX⟩ := local_uniform he
  refine ⟨X,?_⟩
  intro I _ u v n s t h a hn hs ha hv hx hh ht F
  let e := Fintype.equivFin (Tuple v)
  have hpin : ∃ d : ℕ, pinned (placements F e) d ∧ (d:ℝ) ≤ (n:ℝ)^(a*s) := by
    rcases hv with hv|hv
    · exact ⟨_,pinned_card F e,hv⟩
    · exact ⟨_,fun _ _ => (Set.ncard_le_ncard (fun _ h => h.1)).trans (placements_card F e),hv⟩
  obtain ⟨_,hp,hd⟩ := hpin
  obtain ⟨A,hA,hE⟩ := hX hn hs ha hp hd hx (fun _ => h) (fun _ => hh) (t := t)
    (fun _ _ => by simpa using ht)
  let H (x : Tuple v) := A (e x)
  have hy (x : Tuple v) : (1-ε) * h * (n:ℝ)^(1-1/(s:ℝ)) ≤ ({y | H x y}.ncard:ℝ) := hE (e x)
  refine ⟨H,fun f => hA _ (placement_mem F e f),hy,?_⟩
  have hsum := sum_rows (A := H) hy
  rw [tuple_card] at hsum
  exact le_trans (le_of_eq (by ring)) hsum



/-- Corollary 7 with either the full placement count or the count after pinning one edge. -/
theorem partite_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ {I : Type} [Fintype I] {u v : I → ℕ} {n s t : ℕ} {a : ℝ},
      1 ≤ n → 2 ≤ s → 1 ≤ a →
      (((∏ i, v i^(u i-1) : ℕ):ℝ) ≤ (n:ℝ)^(a*s) ∨
        ((∏ i, v i^u i : ℕ):ℝ) ≤ (n:ℝ)^(a*s)) →
      X ≤ (n:ℝ)^(1/(s:ℝ)) → (2:ℝ)^((s:ℝ)+40*√(a*s)) < t →
      ∀ F : Fin s ↪ Tuple u, ∃ H : Tuple v → Fin n → Prop, avoids_partite H F t ∧
        (1-ε) * (∏ i, v i:ℕ) * (n:ℝ)^(1-1/(s:ℝ)) ≤ (partite_edges H:ℝ) := by
  obtain ⟨X,hX⟩ := partite_local he
  refine ⟨X,?_⟩
  intro I _ u v n s t a hn hs ha hv hx ht F
  have h1 : ((1:ℕ):ℝ) ≤ (n:ℝ)^(1/(s:ℝ)) := by
    rw [Nat.cast_one]
    exact one_le_rpow (by exact_mod_cast hn) (by positivity)
  obtain ⟨H,hH,_,h⟩ := hX hn hs ha hv hx h1 (t := t)
    (by simpa using Nat.cast_lt.mp ((sided_width_bound hs ha).trans_lt ht)) F
  exact ⟨H,hH,by simpa using h⟩

end Thresholds.Sided

