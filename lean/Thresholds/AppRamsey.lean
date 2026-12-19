import Thresholds.ColourTheorem
import Thresholds.SidedUniform
import Thresholds.Applications
import Thresholds.KST

/-! The diagonal Ramsey scale from large prime fields and the Kővári–Sós–Turán bound. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Thresholds.Colour Filter Topology Real

/-- A prime just below hk leaves enough vertices even after the size error. -/
theorem ramsey_size {h S : ℕ} (hh : 0 < h) (hS : 2 ≤ S) (Q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ q : ℕ, q.Prime ∧ Q ≤ q ∧ q ≤ h*k ∧
      ∀ n : ℕ, sizeOK q S n → (1-ε) * ((h : ℝ)*k)^S ≤ n := by
  have hs : (1 : ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
  have hc : ContinuousAt (fun δ : ℝ => (1-ε) * (1+δ)^S + δ) 0 := by fun_prop
  have hnear : ∀ᶠ δ : ℝ in 𝓝[>] 0, (1-ε) * (1+δ)^S + δ < 1 :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using sub_lt_self 1 hε))
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioo 0 (1/(S:ℝ)) :=
    Ioo_mem_nhdsGT (one_div_pos.mpr (zero_lt_one.trans_le hs))
  obtain ⟨δ,hδ,hd,hsδ⟩ := (hnear.and hsmall).exists
  have hd' : 0 ≤ 1-δ := sub_nonneg.mpr (hsδ.le.trans (div_le_self zero_le_one hs))
  have hd1 : 0 < 1+δ := by positivity
  have ht : Tendsto (fun k : ℕ => (h : ℝ)*k / (1+δ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by exact_mod_cast hh : (0 : ℝ) < h)).atTop_div_const hd1
  filter_upwards [ht.eventually (prime_above hd Q 2)] with k hk
  obtain ⟨q,hp,hQ,hl,hu,hv⟩ := hk
  rw [mul_div_cancel₀ _ hd1.ne'] at hu
  refine ⟨q,hp,hQ,by exact_mod_cast hu,?_⟩
  intro n hn
  calc
    _ = (1-ε) * (1+δ)^S * ((h : ℝ)*k/(1+δ))^S := by
      rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hd1.ne']
    _ ≤ (1-δ) * ((h : ℝ)*k/(1+δ))^S :=
      mul_le_mul_of_nonneg_right (by linarith only [hδ]) (by positivity)
    _ ≤ (1-δ) * (q : ℝ)^S :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) hd'
    _ ≤ n := by
      have herr := mul_le_mul_of_nonneg_right hv (pow_nonneg (Nat.cast_nonneg q) S)
      rw [div_mul_eq_mul_div] at herr
      linarith only [herr, (abs_le.mp hn).1]


/-- In a largest colour class, counting ordered pairs gives the required
density. The forbidden extension of S singletons excludes a full rectangle. -/
private theorem largest_class {n k S t : ℕ} (hk : 1 ≤ k) (h : ramseyWitness k n 2 S t) :
    ∃ A : Fin n → Fin n → Prop, Sided.avoids A S t ∧ n*(n-1) ≤ k * Sided.ones A := by
  obtain ⟨χ,hχ⟩ := h
  let A (c : Fin k) (i j : Fin n) := j ≠ i ∧ χ (insert j {i}) = c
  obtain ⟨c,_,hc⟩ := Finset.univ.exists_max_image (fun c => Sided.ones (A c))
    ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  refine ⟨A c,?_,?_⟩
  · intro r f hf
    have hb := hχ c (fun i => {r i}) (Finset.singleton_injective.comp r.injective)
      (fun _ => by simp)
    apply hb.not_ge
    rw [← Nat.card_fin t, ← Set.ncard_range_of_injective f.injective]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨j,rfl⟩
    exact ⟨fun i hmem => (hf i j).1 (Finset.mem_singleton.mp hmem), fun i => (hf i j).2⟩
  calc
    n*(n-1) = ∑ _ : Fin n, (n-1) := by simp
    _ ≤ ∑ i : Fin n, ∑ b : Fin k, {j | A b i j}.ncard := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hcover : Set.univ \ {i} ⊆ ⋃ b : Fin k, {j | A b i j} :=
        fun j hj => Set.mem_iUnion.mpr ⟨χ (insert j {i}), hj.2, rfl⟩
      have hs := Set.ncard_le_ncard hcover
      rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ i), Set.ncard_univ, Nat.card_fin] at hs
      exact hs.trans (Set.ncard_iUnion_le_of_fintype _)
    _ = ∑ b : Fin k, Sided.ones (A b) := by rw [Finset.sum_comm]; rfl
    _ ≤ _ := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun b => Sided.ones (A b))
        (Sided.ones (A c)) hc

/-- For fixed S and t the order of a k-colour witness is at most a constant
times k^S. -/
theorem ramsey_upper {S : ℕ} (hS : 2 ≤ S) (t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ}, 1 ≤ k → ramseyWitness k n 2 S t →
      (n : ℝ) ≤ C * (k : ℝ)^S := by
  let a := ((t-1 : ℕ) : ℝ)^(1/(S : ℝ))
  let b := ((S-1 : ℕ) : ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨(a+b+1)^S, by positivity, ?_⟩
  intro n k hk h
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero]
    positivity
  obtain ⟨A,hrect,hcount⟩ := largest_class hk h
  have hkst := Sided.kst (by omega : 1 ≤ S) hrect
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs' : (1 : ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
  let y := (n : ℝ)^(1-1/(S : ℝ))
  have hy : 1 ≤ y := one_le_rpow (Nat.one_le_cast.mpr hn)
    (sub_nonneg.mpr (div_le_self zero_le_one hs'))
  have hle : (n : ℝ)-1 ≤ (k : ℝ) * (a*y+b) := by
    have hm := (Nat.cast_le (α := ℝ)).mpr hcount
    rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one, Nat.cast_mul] at hm
    apply le_of_mul_le_mul_left _ hn'
    refine (hm.trans (mul_le_mul_of_nonneg_left hkst (Nat.cast_nonneg k))).trans_eq ?_
    unfold a b y
    ring
  have hx : (n : ℝ)^(1/(S : ℝ)) ≤ (a+b+1) * k := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hy)
    have he : (n : ℝ)^(1/(S : ℝ)) * y = n := by
      unfold y
      rw [← rpow_add hn', show (1 : ℝ)/S + (1-1/S) = 1 by ring, rpow_one]
    rw [he]
    have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hby := mul_le_mul_of_nonneg_left hy (show 0 ≤ (k : ℝ)*b by positivity)
    have hky := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg k)
    linarith only [hle,hby,hky,hk']
  have he := pow_le_pow_left₀ (by positivity) hx S
  rw [← rpow_mul_natCast hn'.le, one_div_mul_cancel (zero_lt_one.trans_le hs').ne',
    rpow_one, mul_pow] at he
  exact he

end Thresholds.App
