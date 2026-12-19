import Thresholds.WindowDefs

/-! Uniform cutoffs before the final choice of the small parameter. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Window

variable {b s : ℕ} {ε C : ℝ}

theorem tune (hb : 1 ≤ b) (hs : b < s) (he : 0 < ε) (hC : 0 ≤ C) :
    ∃ R L : ℝ, 2*(s : ℝ) ≤ R ∧ 1 ≤ L ∧
      ∀ B E : ℝ, 0 ≤ B → 0 ≤ E → ∃ η : ℝ, 0 < η ∧
        ∀ d : ℝ, 0 < d → d ≤ η →
          E*d + ((b : ℝ)*R^(b-1)*(C/L+B*d)+(2/R)^(s-b)) ≤ ε := by
  have he₃ : 0 < ε/3 := by positivity
  let R := max (2*(s : ℝ)) (2/(ε/3))
  have hR : 2*(s : ℝ) ≤ R := le_max_left _ _
  have hR₂ : 2 ≤ R := by
    have hs₁ : 1 ≤ (s : ℝ) := Nat.one_le_cast.mpr (hb.trans hs.le)
    linarith only [hR, hs₁]
  have hR₀ : 0 < R := lt_of_lt_of_le (by norm_num) hR₂
  have htail : (2/R)^(s-b) ≤ ε/3 := by
    have h₁ : 2/R ≤ 1 := (div_le_iff₀ hR₀).mpr (by rwa [one_mul])
    exact (pow_le_of_le_one (by positivity) h₁ (Nat.sub_pos_of_lt hs).ne').trans
      ((div_le_comm₀ hR₀ he₃).mpr (le_max_right _ _))
  let M := (b : ℝ)*R^(b-1)
  have hM : 0 ≤ M := by positivity
  let L := 1 + M*C/(ε/3)
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hfixed : M*(C/L) ≤ ε/3 := by
    rw [← mul_div_assoc]
    exact (div_le_comm₀ (zero_lt_one.trans_le hL) he₃).mpr
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨R, L, hR, hL, ?_⟩
  intro B E hB hE
  have hpos : 0 < E+M*B+1 := by positivity
  refine ⟨(ε/3)/(E+M*B+1), by positivity, ?_⟩
  intro d hd hη
  have hsmall := (le_div_iff₀ hpos).mp hη
  change E*d + (M*(C/L+B*d)+(2/R)^(s-b)) ≤ ε
  linarith only [hd, hsmall, hfixed, htail]

end Thresholds.Window
