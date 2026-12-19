import Thresholds.AppExtremal

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Real Filter Topology

private theorem palette_between {x y : ℝ} (h : x < y) (hy : 0 < y) (hu : y ≤ 1) :
    ∃ q : ℕ, 0 < q ∧ ∃ C : Set (Fin q),
      x ≤ (C.ncard : ℝ) / q ∧ (C.ncard : ℝ) / q ≤ y := by
  have ht : Tendsto (fun q : ℕ => (⌊y * (q : ℝ)⌋₊ : ℝ) / q) atTop (𝓝 y) :=
    (tendsto_nat_floor_mul_div_atTop hy.le).comp tendsto_natCast_atTop_atTop
  obtain ⟨q, hq, hl⟩ := ((eventually_gt_atTop 0).and (ht.eventually_const_lt h)).exists
  have hf : (⌊y * (q : ℝ)⌋₊ : ℝ) ≤ y * q := Nat.floor_le (by positivity)
  have hc : ⌊y * (q : ℝ)⌋₊ ≤ (Set.univ : Set (Fin q)).ncard := by
    rw [Set.ncard_univ, Nat.card_fin]
    exact Nat.cast_le.mp (hf.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hu))
  obtain ⟨C, _, hC⟩ := Set.exists_subset_card_eq hc
  refine ⟨q, hq, C, ?_⟩
  rw [hC]
  exact ⟨hl.le, (div_le_iff₀ (by positivity)).mpr hf⟩

private theorem palette_slack (e : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ 1-ε ≤ (1-2*δ)^e := by
  have hf : ContinuousAt (fun x : ℝ => (1-2*x)^e) 0 := by fun_prop
  have h0 : 1-ε < (1-2*(0 : ℝ))^e := by simpa using he
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (hpos.and (((gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)).and
    (hf.eventually (le_mem_nhds h0))).filter_mono nhdsWithin_le_nhds)).exists

/-- Choose a finite palette just below the target density, with slack
uniform in the host size and the extension threshold. -/
theorem random_palette (e : ℕ) {S : ℕ} (hs : 2 ≤ S) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ {n t : ℕ}, 0 < t → t ≤ n →
      ∃ q : ℕ, 0 < q ∧ ∃ C : Set (Fin q),
        let p := (C.ncard : ℝ) / q
        (n : ℝ) * p^S ≤ (1-δ) * t ∧ (1-ε) * ((t : ℝ)/n)^((e : ℝ)/S) ≤ p^e := by
  obtain ⟨δ, hδ, hu, hslack⟩ := palette_slack e he
  refine ⟨δ, hδ, by linarith, ?_⟩
  intro n t ht htn
  have hn : (0 : ℝ) < n := by exact_mod_cast ht.trans_le htn
  have hs' : (S : ℝ) ≠ 0 := by positivity
  let z := ((t : ℝ)/n)^(1/(S : ℝ))
  have hz : 0 < z := by unfold z; positivity
  have hz₁ : z ≤ 1 :=
    rpow_le_one (by positivity) ((div_le_one hn).mpr (Nat.cast_le.mpr htn)) (by positivity)
  have hzpow (k : ℕ) : z^k = ((t : ℝ)/n)^((k : ℝ)/S) := by
    unfold z
    rw [← rpow_mul_natCast (by positivity), show 1/(S : ℝ)*k = (k : ℝ)/S by ring]
  have hd : 0 < 1-δ := by linarith
  obtain ⟨q, hq, C, hlo, hhi⟩ := palette_between
    (mul_lt_mul_of_pos_right (by linarith : 1-2*δ < 1-δ) hz)
    (mul_pos hd hz) ((mul_le_of_le_one_left hz.le (by linarith)).trans hz₁)
  refine ⟨q, hq, C, ?_, ?_⟩
  · calc
      _ ≤ (n : ℝ) * ((1-δ)*z)^S :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhi _) hn.le
      _ = (1-δ)^S * (t : ℝ) := by
        rw [mul_pow, hzpow, div_self hs', rpow_one, mul_left_comm, mul_div_cancel₀ _ hn.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_of_le_one hd.le (by linarith) (by omega)) (Nat.cast_nonneg _)
  · rw [← hzpow]
    refine (mul_le_mul_of_nonneg_right hslack (pow_nonneg hz.le e)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hz.le) hlo _

end Thresholds.App
