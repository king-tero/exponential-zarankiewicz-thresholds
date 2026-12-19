import Thresholds.FlagRecord
import Thresholds.FlagBudget
import Thresholds.FlagFibre

/-! Lemma 9. The count works in characteristic two as well. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Flag
open Module

variable {K : Type*} [Field K] [Fintype K] {l k c δ : ℕ}

local instance : Finite (Space K l) :=
  Finite.of_injective (fun V : Space K l => (V : Set (Fin l → K))) SetLike.coe_injective

private def paramEquiv (l : ℕ) : Params l ≃
    Fin (l + 1) × Fin (l + 1) × Fin (l + 1) × Fin (l + 1) × Fin (l + 1) where
  toFun p := (p.H, p.z, p.j, p.k', p.j')
  invFun w := ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

local instance : Fintype (Params l) := Fintype.ofEquiv _ (paramEquiv l).symm

private theorem parameter_bound (P : Set (Params l)) :
    (P.ncard : ℝ) ≤ ((l : ℝ) + 1) ^ 5 := by
  have h := Set.ncard_le_ncard (Set.subset_univ P)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_congr (paramEquiv l)] at h
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  have hc : P.ncard ≤ (l + 1) ^ 5 := by
    convert h using 1
    ring
  exact_mod_cast hc

private theorem subspace_count (hq : 2 * l < Fintype.card K) (k : ℕ) :
    (({U : Space K l | finrank K U = k} : Set _).ncard : ℝ) ≤
      2 * (Fintype.card K : ℝ) ^ ((k : ℝ) * ((l : ℝ) - k)) := by
  simpa using flat_count hq (⊥ : Space K l) ⊤ k

private theorem short_count (hl : 4 ≤ l) (hs : l < 100) (hq : 2 * l < Fintype.card K)
    (a : Fin l → K) (hkc : k ≤ c) (hc : 2 * c ≤ l) (hδ : δ + c ≤ l) :
    ((flags a k c δ).ncard : ℝ) ≤
      (Fintype.card K : ℝ) ^ (mainExponent l k c δ + circuitEta l) := by
  let q : ℝ := Fintype.card K
  have h2 : 2 ≤ q := by unfold q; exact_mod_cast (show 2 ≤ Fintype.card K by omega)
  have hq₀ : 0 < q := by linarith
  let F (n : ℕ) := {U : Space K l | finrank K U = n}
  have hsub : flags a k c δ ⊆ F k ×ˢ F c := fun _ hf => ⟨hf.2.1,hf.2.2.1⟩
  have h1 : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have h2c : (c : ℝ) ≤ l / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show c * 2 ≤ l by omega)
  have hd : (δ : ℝ) ≤ l - (c : ℝ) := by rw [le_sub_iff_add_le]; exact_mod_cast hδ
  have h := flag_short_bound h1 (Nat.cast_nonneg k) (by exact_mod_cast hkc) h2c hd
  calc
    _ ≤ ((F k ×ˢ F c).ncard : ℝ) := by exact_mod_cast Set.ncard_le_ncard hsub
    _ ≤ (2 * q ^ ((k : ℝ) * ((l : ℝ) - k))) * (2 * q ^ ((c : ℝ) * ((l : ℝ) - c))) := by
      rw [Set.ncard_prod, Nat.cast_mul]
      exact mul_le_mul (subspace_count hq k) (subspace_count hq c) (by positivity) (by positivity)
    _ ≤ q ^ ((k : ℝ) * ((l : ℝ) - k) + (c : ℝ) * ((l : ℝ) - c) + 2) := by
      rw [Real.rpow_add hq₀, Real.rpow_add hq₀, Real.rpow_two, pow_two]
      calc
        _ = q ^ ((k : ℝ) * ((l : ℝ) - k)) * q ^ ((c : ℝ) * ((l : ℝ) - c)) * (2 * 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by norm_num) h2) (by positivity)
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (show 1 ≤ q by linarith)
      rw [circuitEta, ite_eq_left (by exact_mod_cast hs)]
      exact h


private abbrev Records (L : Finset (Space K l)) := (↥L × ↥L) × (Fin l → K)

private theorem record_count {L : Finset (Space K l)}
    (hL : L.card ≤ Fintype.card K ^ (2 * compressionSize l * l)) :
    ((Set.univ : Set (Records L)).ncard : ℝ) ≤
      ((Fintype.card K : ℝ) ^ (2 * compressionSize l * l)) ^ 2 * (Fintype.card K : ℝ) ^ l := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  simp only [Records, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin]
  exact_mod_cast Nat.mul_le_mul_right (Fintype.card K ^ l) (show L.card * L.card ≤
    (Fintype.card K ^ (2 * compressionSize l * l)) ^ 2 by
      rw [pow_two]; exact Nat.mul_le_mul hL hL)

/-- The explicit long-flag bound with error 9.05ℓ^{3/2}. -/
theorem flag_long (hl : 100 ≤ l) (hq : 2 * l < Fintype.card K)
    {a : Fin l → K} (ha : ∀ i, a i ≠ 0) (k c δ : ℕ) :
    ((flags a k c δ).ncard : ℝ) ≤
      (Fintype.card K : ℝ) ^ (mainExponent l k c δ + 181 / 20 * l * Real.sqrt l) := by
  by_cases h : (flags a k c δ).Nonempty
  case neg =>
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨⟨U,V⟩,hf⟩ := h
  obtain ⟨_,hkc,hc,_,_⟩ := flag_dims ha hf.1 (by omega)
  change finrank K U ≤ finrank K V at hkc
  change 2 * finrank K V ≤ l at hc
  have hk : finrank K U = k := hf.2.1
  have hv : finrank K V = c := hf.2.2.1
  rw [hk, hv] at hkc
  rw [hv] at hc
  let q : ℝ := Fintype.card K
  have hq' : 128 ≤ q := by unfold q; exact_mod_cast (show 128 ≤ Fintype.card K by omega)
  have hq₀ : 0 < q := by linarith
  have hlq : l < Fintype.card K := by omega
  obtain ⟨L,hL,hcmp⟩ := compression K l hlq
  let P := {p : Params l | Valid p k c δ}
  let F (p : Params l) (r : Records L) :=
    fibre a p k c (slice r.1.1 (cap p)) (envelope a r.1.2 r.2)
  let C (p : Params l) := ⋃ r ∈ (Set.univ : Set (Records L)), F p r
  have hsub : flags a k c δ ⊆ ⋃ p ∈ P, C p := by
    rintro ⟨X,Y⟩ hxy
    obtain ⟨p,hp,N₁,h₁,N₀,h₀,u,hdata⟩ := flag_record (by omega) hlq ha L hcmp hxy
    refine Set.mem_iUnion₂.mpr ⟨p,hp,Set.mem_iUnion₂.mpr
      ⟨((⟨N₁,h₁⟩,⟨N₀,h₀⟩),u),Set.mem_univ _,?_⟩⟩
    exact ⟨hxy.2.1,hxy.2.2.1,hxy.1.2.1,hxy.1.2.2.1,hdata⟩
  let T := q ^ (mainExponent l k c δ + 181 / 20 * l * Real.sqrt l)
  have hparam : 0 < ((l : ℝ) + 1)^5 := by positivity
  calc
    _ ≤ ((⋃ p ∈ P, C p).ncard : ℝ) := by exact_mod_cast Set.ncard_le_ncard hsub
    _ ≤ ((l : ℝ) + 1)^5 * (T / ((l : ℝ) + 1)^5) := by
      apply ncard_biUnion_real (parameter_bound P) (by unfold T; positivity)
      intro p hp
      have hinner : ((C p).ncard : ℝ) ≤
          ((q ^ (2 * compressionSize l * l)) ^ 2 * q ^ l) *
            (32 * q ^ fibreExponent p k c) := by
        refine ncard_biUnion_real (record_count hL) (by positivity) ?_
        intro r _
        exact fibre_count hq ha p k c hc _ _
      apply (le_div_iff₀ hparam).mpr
      rw [mul_comm]
      apply (mul_le_mul_of_nonneg_left hinner hparam.le).trans
      rw [← mul_assoc]
      exact flag_budget_sharp hl hq' hkc hc hp
    _ = _ := mul_div_cancel₀ T hparam.ne'

/-- Lemma 9, with the exact error used in the circuit count. -/
theorem flag_count (hl : 4 ≤ l) (hq : 2 * l < Fintype.card K)
    {a : Fin l → K} (ha : ∀ i, a i ≠ 0) (k c δ : ℕ) :
    ((flags a k c δ).ncard : ℝ) ≤
      (Fintype.card K : ℝ) ^ (mainExponent l k c δ + circuitEta l) := by
  rcases lt_or_ge l 100 with hs|hs
  · by_cases h : (flags a k c δ).Nonempty
    case neg =>
      rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty, Nat.cast_zero]
      positivity
    obtain ⟨⟨U,V⟩,hf⟩ := h
    obtain ⟨_,hkc,hc,_,hd⟩ := flag_dims ha hf.1 (by omega)
    rw [← hf.2.1, ← hf.2.2.1, ← hf.2.2.2]
    exact short_count hl hs hq a hkc hc hd
  · apply (flag_long hs hq ha k c δ).trans
    have hq₁ : 1 ≤ (Fintype.card K : ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card K by omega)
    apply Real.rpow_le_rpow_of_exponent_le hq₁
    rw [circuitEta, ite_eq_right (not_lt.mpr (by exact_mod_cast hs))]
    linarith only [mul_nonneg (Nat.cast_nonneg l) (Real.sqrt_nonneg l)]

end Thresholds.Flag
end

