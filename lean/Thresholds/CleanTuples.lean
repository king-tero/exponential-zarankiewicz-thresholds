import Thresholds.Experiment
import Thresholds.CleanRows

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Clean
open Module

/-- The first relation coefficient is fixed. Forgetting it is injective. -/
theorem coeffs_count (K : Type*) [Field K] [Fintype K] {l : ℕ} (hl : 0 < l) :
    (coeffs K l).ncard ≤ Fintype.card K ^ (l - 1) := by
  cases l with
  | zero => omega
  | succ n =>
    let tail (a : Fin (n + 1) → K) (i : Fin n) := a i.succ
    have hi : Set.InjOn tail (coeffs K (n + 1)) := by
      intro a ha b hb h
      funext i
      refine Fin.cases ?_ (fun j => congrFun h j) i
      exact (ha.2 0 rfl).trans (hb.2 0 rfl).symm
    have h := Set.ncard_le_ncard_of_injOn tail (fun _ _ => Set.mem_univ _) hi
    rw [Set.ncard_univ, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card] at h
    exact h

variable {K : Type*} [Field K] {l L B : ℕ}

/-- Transpose the coordinate rows to recover the tuple of points. -/
private def fromRows (L B : ℕ) (U V : Flag.Space K l) :
    ((Fin L → U) × (Fin B → V)) → Fin l → Point K L B :=
  fun r i => (fun j => (r.1 j).val i, fun j => (r.2 j).val i)

private theorem mem_fromRows (t : Fin l → Point K L B) :
    t ∈ Set.range (fromRows L B (rows (first K L B) t) (rows (allRows K L B) t)) := by
  have hx (j : Fin L) : (fun i => (t i).1 j) ∈ rows (first K L B) t := by
    refine ⟨fun x : Point K L B => x.1 j, Submodule.subset_span ?_, rfl⟩
    exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
  have hy (j : Fin B) : (fun i => (t i).2 j) ∈ rows (allRows K L B) t := by
    refine ⟨fun x : Point K L B => x.2 j, Submodule.mem_sup_right ?_, rfl⟩
    exact Submodule.subset_span ⟨j, rfl⟩
  exact ⟨(fun j => ⟨_, hx j⟩, fun j => ⟨_, hy j⟩), rfl⟩

variable [Fintype K]

private theorem fromRows_count (L B : ℕ) (U V : Flag.Space K l) :
    ((Set.range (fromRows L B U V)).ncard : ℝ) ≤
      (Fintype.card K : ℝ) ^ ((L : ℝ) * finrank K U + (B : ℝ) * finrank K V) := by
  have hq : 0 < (Fintype.card K : ℝ) := by positivity
  rw [← Set.image_univ]
  refine (Nat.cast_le.mpr (Set.ncard_image_le (Set.toFinite _))).trans ?_
  rw [Set.ncard_univ, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
    Module.natCard_eq_pow_finrank (K := K) (V := U),
    Module.natCard_eq_pow_finrank (K := K) (V := V), Nat.card_eq_fintype_card]
  rw [Real.rpow_add hq, Real.rpow_natCast_mul hq.le, Real.rpow_natCast_mul hq.le,
    Real.rpow_natCast, Real.rpow_natCast]
  simp only [Nat.cast_mul, Nat.cast_pow, ← pow_mul]
  rw [Nat.mul_comm L, Nat.mul_comm B]

variable {H C : Functions K (Point K L B)}

/-- Count tuples first by their flags, then by the coordinate rows for a fixed flag. -/
theorem stratum_count (h : Spaces H C) (hl : 4 ≤ l) (hq : 2 * l < Fintype.card K)
    {a : Fin l → K} (ha : a ∈ coeffs K l) (v : ℕ × ℕ × ℕ) :
    ((stratum H a v).ncard : ℝ) ≤
      (Fintype.card K : ℝ) ^ (Flag.mainExponent l v.1 v.2.1 v.2.2 + circuitEta l +
        (L : ℝ) * v.1 + (B : ℝ) * v.2.1) := by
  let : Finite (Flag.Space K l) :=
    Finite.of_injective (fun U : Flag.Space K l => (U : Set (Fin l → K))) SetLike.coe_injective
  let F (f : Flag.Space K l × Flag.Space K l) := Set.range (fromRows L B f.1 f.2)
  have hcover : stratum H a v ⊆ ⋃ f ∈ Flag.flags a v.1 v.2.1 v.2.2, F f := by
    rintro t ⟨ht, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨(rows (first K L B) t, rows (allRows K L B) t),
      ⟨(circuit_flag h ht).1, rfl, rfl, rfl⟩, mem_fromRows t⟩
  have hpos : 0 < (Fintype.card K : ℝ) := by positivity
  rw [add_assoc _ ((L : ℝ) * v.1), Real.rpow_add hpos]
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard hcover)).trans ?_
  refine Flag.ncard_biUnion_real (Flag.flag_count hl hq ha.1 _ _ _) (by positivity) ?_
  intro f hf
  rw [← hf.2.1, ← hf.2.2.1]
  exact fromRows_count L B f.1 f.2

end Thresholds.Clean
end

