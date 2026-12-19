import Thresholds.FibreExp
import Thresholds.FlatCount

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Flag
open Module

variable {K : Type*} [Field K] [Fintype K] {l : ℕ}

/-- Flags consistent with the compressed spaces `X, W` and the recorded dimensions. -/
def fibre (a : Fin l → K) (p : Params l) (k c : ℕ) (X W : Space K l) :
    Set (Space K l × Space K l) :=
  {f | finrank K f.1 = k ∧ finrank K f.2 = c ∧ f.1 ≤ f.2 ∧ f.2 ≤ orth a f.2 ∧
    ∃ M B : Space K l, M ≤ X ∧ finrank K M = p.z.val ∧
      finrank K X ≤ p.z.val + (l - 2 * c) ∧ 2 * finrank K W + p.H.val ≤ l ∧
      B ≤ W ∧ finrank K B = p.k'.val ∧ finrank K (B ⊓ M : Space K l) = p.j'.val ∧
      B ≤ f.1 ∧ finrank K (f.1 ⊔ M : Space K l) + p.j.val = k + p.z.val ∧ M ≤ f.2}

/-- A uniform real bound for a union indexed by a finite set. -/
theorem ncard_biUnion_real {α β : Type*} [Finite α] {S : Set α} {F : α → Set β}
    {A B : ℝ} (ha : (S.ncard : ℝ) ≤ A) (hb : 0 ≤ B)
    (h : ∀ x ∈ S, ((F x).ncard : ℝ) ≤ B) :
    ((⋃ x ∈ S, F x).ncard : ℝ) ≤ A * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hb)
  clear ha
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert x S hx _ ih =>
    rw [Set.biUnion_insert, Set.ncard_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_comm]
    refine le_trans (Nat.cast_le.mpr (Set.ncard_union_le _ _)) ?_
    rw [Nat.cast_add]
    exact add_le_add (h x (Set.mem_insert _ _)) (ih fun y hy => h y (Set.mem_insert_of_mem _ hy))

/-- First choose `M`, then a `j'`-space in it, then lift this space to `B` and `U`.
Only the sum dimension of `U` and `M` is needed for the final isotropic extension. -/
private def fibreCover (a : Fin l → K) (p : Params l) (k c : ℕ) (X W : Space K l) :
    Set (Space K l × Space K l) :=
  ⋃ M ∈ {M : Space K l | ⊥ ≤ M ∧ M ≤ X ∧ finrank K M = p.z.val},
  ⋃ J ∈ {J : Space K l | ⊥ ≤ J ∧ J ≤ M ∧ finrank K J = p.j'.val},
  ⋃ B ∈ {B : Space K l | J ≤ B ∧ B ≤ W ∧ finrank K B = p.k'.val},
  ⋃ U ∈ {U : Space K l | B ≤ U ∧ U ≤ ⊤ ∧ finrank K U = k},
    if finrank K (U ⊔ M : Space K l) + p.j.val = k + p.z.val then
      Prod.mk U '' {V : Space K l | U ⊔ M ≤ V ∧ V ≤ orth a V ∧ finrank K V = c}
    else ∅

omit [Fintype K] in
private theorem fibre_subset_cover (a : Fin l → K) (p : Params l) (k c : ℕ) (X W : Space K l) :
    fibre a p k c X W ⊆ fibreCover a p k c X W := by
  rintro ⟨U, V⟩ ⟨hU, hV, hUV, hi, M, B, hMX, hM, _, _, hBW, hB, hJ, hBU, hd, hMV⟩
  simp only [fibreCover, Set.mem_iUnion₂, Set.mem_ofPred_eq]
  refine ⟨M, ⟨bot_le, hMX, hM⟩, B ⊓ M, ⟨bot_le, inf_le_right, hJ⟩, B,
    ⟨inf_le_left, hBW, hB⟩, U, ⟨hBU, le_top, hU⟩, ?_⟩
  rw [ite_eq_left hd]
  exact ⟨V, ⟨sup_le hUV hMV, hi, hV⟩, rfl⟩

/-- Four flat choices and one isotropic extension cost a factor of at most `2 ^ 5`.
The needed inequalities among recorded dimensions follow from any flag in the fibre. -/
theorem fibre_count (hq : 2 * l < Fintype.card K) {a : Fin l → K} (ha : ∀ i, a i ≠ 0)
    (p : Params l) (k c : ℕ) (hc : 2 * c ≤ l) (X W : Space K l) :
    ((fibre a p k c X W).ncard : ℝ) ≤ 32 * (Fintype.card K : ℝ) ^ fibreExponent p k c := by
  let : Finite (Space K l) :=
    Finite.of_injective (fun V : Space K l => (V : Set (Fin l → K))) SetLike.coe_injective
  let q : ℝ := Fintype.card K
  have hq1 : 1 ≤ q := by
    have hcard : 1 ≤ Fintype.card K := Fintype.card_pos
    unfold q
    exact_mod_cast hcard
  have hpos : 0 < q := zero_lt_one.trans_le hq1
  by_cases h : (fibre a p k c X W).Nonempty
  case neg =>
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hpos.le _)
  obtain ⟨_, _, _, _, _, M₀, B₀, _, _, hX, hW, _, hB, hJ, _⟩ := h
  have hx : (finrank K X : ℝ) + 2 * c ≤ (p.z.val : ℝ) + l := by
    exact_mod_cast (show finrank K X + 2 * c ≤ p.z.val + l by omega)
  have hw : 2 * (finrank K W : ℝ) + p.H.val ≤ l := by exact_mod_cast hW
  have hj : (p.j'.val : ℝ) ≤ p.k'.val := by
    rw [← hB, ← hJ]
    exact_mod_cast Submodule.finrank_mono (inf_le_left : B₀ ⊓ M₀ ≤ B₀)

  let t := (k : ℝ) + p.z.val - p.j.val
  let eM := (p.z.val : ℝ) * ((l : ℝ) - 2 * c)
  let eJ := (p.j'.val : ℝ) * ((p.z.val : ℝ) - p.j'.val)
  let eB := ((p.k'.val : ℝ) - p.j'.val) * (((l : ℝ) - p.H.val) / 2 - p.k'.val)
  let eU := ((k : ℝ) - p.k'.val) * ((l : ℝ) - k)
  let eV := flagIsotropic ((l : ℝ) - 2 * t) ((c : ℝ) - t) + ((c : ℝ) - t)
  have hprod : 32 * q ^ fibreExponent p k c =
      (2 * q ^ eM) * ((2 * q ^ eJ) * ((2 * q ^ eB) * ((2 * q ^ eU) * (2 * q ^ eV)))) := by
    have he : fibreExponent p k c = eM + (eJ + (eB + (eU + eV))) := by
      unfold fibreExponent flagSupport eM eJ eB eU eV t
      ring
    rw [he]
    simp only [Real.rpow_add hpos]
    ring
  change _ ≤ 32 * q ^ fibreExponent p k c
  rw [hprod]
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard (fibre_subset_cover a p k c X W))).trans ?_
  unfold fibreCover
  refine ncard_biUnion_real ?_ (by positivity) ?_
  · refine (flat_count hq ⊥ X p.z.val).trans ?_
    rw [finrank_bot, Nat.cast_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1
      (mul_le_mul_of_nonneg_left (by linarith only [hx]) (Nat.cast_nonneg _))) (by norm_num)
  intro M hM
  refine ncard_biUnion_real ?_ (by positivity) ?_
  · have h := flat_count hq ⊥ M p.j'.val
    rw [hM.2.2, finrank_bot, Nat.cast_zero, sub_zero] at h
    exact h
  intro J hJ'
  refine ncard_biUnion_real ?_ (by positivity) ?_
  · refine (flat_count hq J W p.k'.val).trans ?_
    rw [hJ'.2.2]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1
      (mul_le_mul_of_nonneg_left (by linarith only [hw]) (sub_nonneg.mpr hj))) (by norm_num)
  intro B hB'
  refine ncard_biUnion_real ?_ (by positivity) ?_
  · have h := flat_count hq B ⊤ k
    rw [hB'.2.2, finrank_top, finrank_pi, Fintype.card_fin] at h
    exact h
  intro U _
  split
  · rename_i hd
    have ht : (finrank K (U ⊔ M : Space K l) : ℝ) = t := by
      unfold t
      rw [eq_sub_iff_add_eq]
      exact_mod_cast hd
    have h := iso_count hq ha (U ⊔ M) c
    rw [ht] at h
    exact (Nat.cast_le.mpr (Set.ncard_image_le (Set.toFinite _))).trans h
  · rw [Set.ncard_empty, Nat.cast_zero]
    positivity

end Thresholds.Flag
end

