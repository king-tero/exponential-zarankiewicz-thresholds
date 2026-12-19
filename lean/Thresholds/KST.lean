import Thresholds.KSTMean
import Thresholds.KSTCount
import Thresholds.ColourGraph

/-! Kővári–Sós–Turán bounds for rectangular arrays and simple graphs. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Sided

theorem kst {m n s t : ℕ} {A : Fin m → Fin n → Prop} (hs : 1 ≤ s) (h : avoids A s t) :
    (ones A : ℝ) ≤ ((t-1 : ℕ) : ℝ)^(1/(s : ℝ)) * m * (n : ℝ)^(1-1/(s : ℝ)) +
      ((s-1 : ℕ) : ℝ) * n := by
  rw [← sum_colDegree]
  exact kst_mean _ hs (kst_count h)

end Thresholds.Sided

namespace Thresholds.Colour

theorem kst_graph (n t : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    2 * (SimpleGraph.extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) ≤
      ((t-1 : ℕ) : ℝ)^(1/(s : ℝ)) * n * (n : ℝ)^(1-1/(s : ℝ)) + ((s-1 : ℕ) : ℝ) * n := by
  rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
  conv_lhs => rw [← Fintype.card_fin n]
  rw [SimpleGraph.extremalNumber_le_iff_of_nonneg _ (by positivity)]
  intro G _ hG
  rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
  have h : Sided.avoids G.Adj s t := (free_iff G s t).mpr hG
  have he : Sided.ones G.Adj = 2 * G.edgeFinset.card := by
    change ∑ i, (G.neighborSet i).ncard = _
    simp_rw [SimpleGraph.ncard_neighborSet]
    exact G.sum_degrees_eq_twice_card_edges
  simpa only [he, Nat.cast_mul, Nat.cast_ofNat] using Sided.kst hs h

theorem kst_upper (n t : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    (SimpleGraph.extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) ≤
      ((((t-1 : ℕ) : ℝ)^(1/(s : ℝ)) + ((s-1 : ℕ) : ℝ))/2) * (n : ℝ)^(2-1/(s : ℝ)) := by
  have hs' : 1 ≤ s := by omega
  have hp : 0 ≤ 1 - 1/(s : ℝ) :=
    sub_nonneg.mpr (div_le_self zero_le_one (Nat.one_le_cast.mpr hs'))
  have hn : (n : ℝ) ≤ (n : ℝ)^(2-1/(s : ℝ)) := by
    rcases n.eq_zero_or_pos with hn | hn
    · rw [hn, Nat.cast_zero]
      positivity
    exact Real.self_le_rpow_of_one_le (Nat.one_le_cast.mpr hn) (by linarith only [hp])
  rw [div_mul_eq_mul_div, le_div_iff₀' (by norm_num : (0 : ℝ) < 2), add_mul]
  refine (kst_graph n t hs').trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hn (by positivity)))
  rw [show (2 : ℝ) - 1/(s : ℝ) = 1 + (1 - 1/(s : ℝ)) by ring,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg n) zero_le_one hp, Real.rpow_one, mul_assoc]

end Thresholds.Colour
