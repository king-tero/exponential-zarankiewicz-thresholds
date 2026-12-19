import Thresholds.FlagLinear
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Flag

open Module

variable {K : Type*} [Field K] [Fintype K] {l : ℕ}

local instance : Finite (Space K l) :=
  Finite.of_injective (fun V : Space K l => (V : Set (Fin l → K))) SetLike.coe_injective

private def extensions (P : Space K l → Prop) (H : Space K l) (c : ℕ) : Set (Space K l) :=
  {V | H ≤ V ∧ P V ∧ finrank K V = c}

private theorem space_card (W : Space K l) :
    ((W : Set (Fin l → K)).ncard : ℝ) = (Fintype.card K : ℝ) ^ finrank K W := by
  rw [← Nat.card_coe_set_eq]
  change (Nat.card W : ℝ) = _
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, Nat.cast_pow]

private theorem incidence (P : Space K l → Prop) (H W : Space K l) (c : ℕ)
    (B : ℝ) (hB : 0 ≤ B)
    (hcontain : ∀ V, H ≤ V → P V → V ≤ W)
    (hstep : ∀ x : Fin l → K, x ∉ H →
      ((extensions P (H ⊔ Submodule.span K {x}) c).ncard : ℝ) ≤ B) :
    ((extensions P H c).ncard : ℝ) *
      ((Fintype.card K : ℝ) ^ c - (Fintype.card K : ℝ) ^ finrank K H) ≤
      (Fintype.card K : ℝ) ^ finrank K W * B := by
  classical
  let : Fintype (Space K l) := Fintype.ofFinite _
  let r := fun (V : Space K l) (x : Fin l → K) => x ∈ V ∧ x ∉ H
  rw [← space_card W, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
    ← nsmul_eq_mul, ← nsmul_eq_mul]
  apply Finset.card_nsmul_le_card_nsmul r
  · intro V hV
    obtain ⟨hHV, hp, hdim⟩ := Set.mem_toFinset.mp hV
    have he : (↑(Finset.bipartiteAbove r (W : Set (Fin l → K)).toFinset V) : Set _) =
        (V : Set (Fin l → K)) \ (H : Set _) := by
      ext x
      rw [Finset.mem_coe, Finset.mem_bipartiteAbove, Set.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨hcontain V hHV hp h.1, h⟩⟩
    have hsub : (H : Set (Fin l → K)) ⊆ (V : Set _) := hHV
    rw [← Set.ncard_coe_finset, he, Set.ncard_sdiff hsub,
      Nat.cast_sub (Set.ncard_le_ncard hsub), space_card V, space_card H, hdim]
  · intro x _
    by_cases hx : x ∈ H
    · have he : Finset.bipartiteBelow r (extensions P H c).toFinset x = ∅ := by
        ext V
        simp [Finset.mem_bipartiteBelow, r, hx]
      simpa [he] using hB
    · apply le_trans _ (hstep x hx)
      rw [← Set.ncard_coe_finset]
      apply Nat.cast_le.mpr
      refine Set.ncard_le_ncard ?_
      intro V hV
      obtain ⟨hs, hv, _⟩ := (Finset.mem_bipartiteBelow r).mp hV
      obtain ⟨hHV, hp, hdim⟩ := Set.mem_toFinset.mp hs
      exact ⟨sup_le hHV ((Submodule.span_singleton_le_iff_mem x V).mpr hv), hp, hdim⟩


private theorem incidence_step {q n e e' : ℝ} {m h c t : ℕ}
    (hq : 1 ≤ q) (ht : (t : ℝ) < q) (hc : h < c) (hn : 0 ≤ n)
    (he : e = (m : ℝ) - c + e')
    (hi : n * (q ^ c - q ^ h) ≤ q ^ m * (q * q ^ e' / (q - t))) :
    n * (q - ((t + 1 : ℕ) : ℝ)) ≤ q * q ^ e := by
  have hq0 : 0 < q := by linarith
  have hpow : q ^ h * q ≤ q ^ c := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hq hc
  have hloss : (q - ((t + 1 : ℕ) : ℝ)) * q ^ c ≤ (q ^ c - q ^ h) * (q - t) := by
    push_cast
    linarith only [hpow, mul_nonneg (pow_nonneg hq0.le h) (Nat.cast_nonneg (α := ℝ) t)]
  rw [← mul_div_assoc] at hi
  apply (mul_le_mul_iff_left₀ (pow_pos hq0 c)).mp
  calc
    _ ≤ n * (q ^ c - q ^ h) * (q - t) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hloss hn
    _ ≤ q ^ m * (q * q ^ e') := (le_div_iff₀ (sub_pos.mpr ht)).mp hi
    _ = q * q ^ e * q ^ c := by
      rw [mul_left_comm, mul_assoc q (q ^ e), ← Real.rpow_natCast q m,
        ← Real.rpow_natCast q c, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
      have heq : (m : ℝ) + e' = e + c := by linarith
      rw [heq]


/-- Reserve the factor q − t at t remaining extensions, so the loss telescopes. -/
private theorem extensions_weighted (hq : 2 * l < Fintype.card K)
    (P : Space K l → Prop) (W : Space K l → Space K l) (E : ℝ → ℝ)
    (c : ℕ) (hc : c ≤ l) (hbase : E c = 0)
    (hrec : ∀ H : Space K l, E (finrank K H) =
      (finrank K (W H) : ℝ) - c + E ((finrank K H : ℝ) + 1))
    (hcontain : ∀ H V, H ≤ V → P V → V ≤ W H)
    (H : Space K l) (t : ℕ) (ht : finrank K H + t = c) :
    ((extensions P H c).ncard : ℝ) * ((Fintype.card K : ℝ) - t) ≤
      (Fintype.card K : ℝ) * (Fintype.card K : ℝ) ^ E (finrank K H) := by
  let q := (Fintype.card K : ℝ)
  have hq1 : 1 ≤ q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α := K)).le
  induction t generalizing H with
  | zero =>
    rw [Nat.add_zero] at ht
    have hsub : extensions P H c ⊆ {H} := by
      rintro V ⟨hHV, _, hdim⟩
      exact (Submodule.eq_of_le_of_finrank_eq hHV (ht.trans hdim.symm)).symm
    have hcard := Set.ncard_le_ncard hsub
    rw [Set.ncard_singleton] at hcard
    rw [ht, hbase, Real.rpow_zero, Nat.cast_zero, sub_zero, mul_one]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hcard)
  | succ t ih =>
    have hqt : (t : ℝ) < q := by unfold q; exact_mod_cast (show t < Fintype.card K by omega)
    apply incidence_step hq1 hqt (show finrank K H < c by omega)
      (Nat.cast_nonneg _) (hrec H)
    apply incidence P H (W H) c _ _ (hcontain H)
    · intro x hx
      apply (le_div_iff₀ (sub_pos.mpr hqt)).mpr
      have hr := Submodule.finrank_sup_span_singleton hx
      have hi := ih (H ⊔ Submodule.span K {x}) (by rw [hr]; omega)
      rw [hr, Nat.cast_add, Nat.cast_one] at hi
      exact hi
    · exact div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
        (sub_pos.mpr hqt).le


private theorem extensions_bound (hq : 2 * l < Fintype.card K)
    (P : Space K l → Prop) (W : Space K l → Space K l) (E : ℝ → ℝ)
    (H : Space K l) (c : ℕ) (hbase : E c = 0)
    (hrec : ∀ U : Space K l, E (finrank K U) =
      (finrank K (W U) : ℝ) - c + E ((finrank K U : ℝ) + 1))
    (hcontain : ∀ U V, U ≤ V → P V → V ≤ W U) :
    ((extensions P H c).ncard : ℝ) ≤
      2 * (Fintype.card K : ℝ) ^ E (finrank K H) := by
  have hq0 : 0 < (Fintype.card K : ℝ) := by positivity
  by_cases h : (extensions P H c).Nonempty
  · obtain ⟨V, hHV, _, hdim⟩ := h
    have hc : c ≤ l := by simpa [hdim] using V.finrank_le
    have hh := Submodule.finrank_mono hHV
    let t := c - finrank K H
    have ht : finrank K H + t = c := by unfold t; omega
    have hhalf : (Fintype.card K : ℝ) / 2 ≤ (Fintype.card K : ℝ) - t := by
      have h2 : 2 * (t : ℝ) < Fintype.card K := by
        exact_mod_cast (show 2 * t < Fintype.card K by omega)
      linarith
    have ha := extensions_weighted hq P W E c hc hbase hrec hcontain H t ht
    have hb := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (extensions P H c).ncard)
    apply (mul_le_mul_iff_right₀ hq0).mp
    linarith only [ha, hb]
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hq0.le _)

theorem flat_count (hq : 2 * l < Fintype.card K) (H W : Space K l) (c : ℕ) :
    (({V : Space K l | H ≤ V ∧ V ≤ W ∧ finrank K V = c} : Set _).ncard : ℝ) ≤
      2 * (Fintype.card K : ℝ) ^ (((c : ℝ) - finrank K H) * ((finrank K W : ℝ) - c)) := by
  refine extensions_bound hq (fun V => V ≤ W) (fun _ => W)
    (fun h => ((c : ℝ) - h) * ((finrank K W : ℝ) - c)) H c ?_ ?_ (fun _ _ _ hv => hv)
  · ring
  · intro U
    ring

theorem iso_count (hq : 2 * l < Fintype.card K) {a : Fin l → K}
    (ha : ∀ i, a i ≠ 0) (H : Space K l) (c : ℕ) :
    (({V : Space K l | H ≤ V ∧ V ≤ orth a V ∧ finrank K V = c} : Set _).ncard : ℝ) ≤
      2 * (Fintype.card K : ℝ) ^
        (flagIsotropic ((l : ℝ) - 2 * finrank K H) ((c : ℝ) - finrank K H) +
          ((c : ℝ) - finrank K H)) := by
  refine extensions_bound hq (fun V => V ≤ orth a V) (orth a)
    (fun h => flagIsotropic ((l : ℝ) - 2 * h) ((c : ℝ) - h) + ((c : ℝ) - h)) H c ?_ ?_
    (fun _ _ huv hv => hv.trans (orth_anti a huv))
  · unfold flagIsotropic
    ring
  · intro U
    have hdim : (finrank K (orth a U) : ℝ) = (l : ℝ) - finrank K U := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast orth_dim ha U
    rw [hdim]
    unfold flagIsotropic
    ring

end Thresholds.Flag
end
