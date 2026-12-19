import Thresholds.Circuit
import Thresholds.Uniform

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds

open Finset

/-- Dimension triples for length l. The k ≤ L₀ + 1 restriction is retained. -/
def dimensionTriples (l L₀ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Icc 1 (l / 2)) ×ˢ (Icc 1 (l / 2)) ×ˢ (Icc 1 l)).filter fun (k,c,δ) =>
    k ≤ c ∧ k ≤ L₀ + 1 ∧ δ ≤ l - c

theorem dimension_count (l L₀ : ℕ) : ((dimensionTriples l L₀).card : ℝ) ≤ (l : ℝ)^3 / 4 := by
  have h : (dimensionTriples l L₀).card ≤ l / 2 * (l / 2 * l) := by
    unfold dimensionTriples
    refine (card_filter_le _ _).trans ?_
    simp [card_product, Nat.card_Icc]
  have h' : ((dimensionTriples l L₀).card : ℝ) ≤ ((l / 2 : ℕ) : ℝ) *
      (((l / 2 : ℕ) : ℝ) * l) := by exact_mod_cast h
  have hf : ((l / 2 : ℕ) : ℝ) ≤ (l : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast Nat.div_mul_le_self l 2
  refine h'.trans ?_
  calc
    _ ≤ (l : ℝ) / 2 * ((l : ℝ) / 2 * l) := by gcongr
    _ = _ := by ring

/-- K is S for the main construction and the smaller part size bound in Section 7. -/
def lowerCuts (K : ℕ) : ℕ := ⌈(K : ℝ) / 16⌉₊
def cubicRows (K : ℕ) : ℕ := ⌈(K : ℝ) / 4⌉₊

def tripleExponent (S K w l : ℕ) (v : ℕ × ℕ × ℕ) : ℝ :=
  let D := S + lowerCuts K + w
  let L₀ := cubicRows K + w
  rawCircuit l S v.1 v.2.1 v.2.2 (S+D) D (lowerCuts K) L₀

theorem triple_bound {S K w l : ℕ} (hS : 32 ≤ S) (hK : K ≤ S) (hl : 4 ≤ l) (hlK : l ≤ K)
    (hw : 21 * Real.sqrt S ≤ w) {v : ℕ × ℕ × ℕ}
    (hv : v ∈ dimensionTriples l (cubicRows K + w)) :
    tripleExponent S K w l v ≤ -((l : ℝ) * Real.sqrt S) / 20 := by
  rcases v with ⟨k,c,δ⟩
  simp only [dimensionTriples, mem_filter, mem_product, mem_Icc] at hv
  obtain ⟨⟨⟨hk,_⟩, ⟨_,hc⟩, _⟩,hkc,hkL,hδ⟩ := hv
  have hs : (32 : ℝ) ≤ S := by exact_mod_cast hS
  have hks : (K : ℝ) ≤ S := by exact_mod_cast hK
  have hlk : (l : ℝ) ≤ K := by exact_mod_cast hlK
  have hP : (K : ℝ) / 16 ≤ lowerCuts K := Nat.le_ceil _
  have hR : (K : ℝ) / 4 ≤ cubicRows K := Nat.le_ceil _
  have hP' : (lowerCuts K : ℝ) < (K : ℝ) / 16 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hR' : (cubicRows K : ℝ) < (K : ℝ) / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  unfold tripleExponent
  dsimp only
  apply circuit_bound (w := (w : ℝ))
  · exact_mod_cast hl
  · exact hlk.trans hks
  · exact_mod_cast hk
  · exact_mod_cast hkc
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (by omega : c * 2 ≤ l)
  · rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : δ + c ≤ l)
  · push_cast
    linarith [Nat.cast_nonneg (α := ℝ) w]
  · exact_mod_cast hkL
  · linarith
  · push_cast
    linarith
  · push_cast
    ring
  · push_cast
    rfl
  · exact hw

/-- Sum of the upper bounds on the expected number of ordered minimal dependencies,
normalised by q^S. Each exponent already includes the cost of the coefficients. -/
def normalisedCount (q S K w : ℕ) : ℝ :=
  ∑ l ∈ Icc 4 K, ∑ v ∈ dimensionTriples l (cubicRows K + w),
    (q : ℝ) ^ tripleExponent S K w l v

theorem count_by_lengths {q S K w : ℕ} (hS : 32 ≤ S) (hK : K ≤ S)
    (hw : 21 * Real.sqrt S ≤ w) (hq : 1 ≤ q) :
    normalisedCount q S K w ≤
      ∑ l ∈ Icc 4 K, (l : ℝ)^3 / 4 * (q : ℝ) ^ (-((l : ℝ) * Real.sqrt S) / 20) := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  apply sum_le_sum
  intro l hl
  obtain ⟨hl,hlK⟩ := mem_Icc.mp hl
  refine le_trans (sum_le_card_nsmul _ _ ((q : ℝ) ^ (-((l : ℝ) * Real.sqrt S) / 20)) ?_) ?_
  · intro v hv
    exact Real.rpow_le_rpow_of_exponent_le hqr (triple_bound hS hK hl hlK hw hv)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (dimension_count _ _) (by positivity)

theorem count_uniform {q S K w : ℕ} (hS : 32 ≤ S) (hK : K ≤ S)
    (hw : 21 * Real.sqrt S ≤ w) (hp : IsPrimePow q) (hq : 2 * S < q) :
    normalisedCount q S K w ≤ 35 * (q : ℝ) ^ (-(113 / 100 : ℝ)) := by
  refine (count_by_lengths hS hK hw hp.one_lt.le).trans ?_
  refine le_trans ?_ (uniform_length_decay hp hq hS)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hK) (fun _ _ _ => by positivity)

end Thresholds
end
