import Thresholds.OffPaint
import Thresholds.OffMatrix
import Thresholds.OffMoment
import Thresholds.AppGrouping

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Off

open Thresholds.Clean Thresholds.Geo Thresholds.App

variable {Ω K : Type*} [Fintype Ω] [Nonempty Ω] [Fintype K] [Field K] [DecidableEq K]
  {M s t L : ℕ} {χ : Ω → Finset (Fin M) → K}

private theorem good_min {B : Set Ω} {f : Ω → ℝ} {r : ℝ}
    (hb : prob B ≤ 1/2) (hf : ∀ x, 0 ≤ f x) (hm : average f ≤ r) :
    ∃ x, x ∉ B ∧ f x ≤ 2*r := by
  classical
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image Bᶜ f (Set.toFinite _)
    (exists_outside (hb.trans_lt (by norm_num)))
  refine ⟨x, hx, ?_⟩
  have hpoint (y : Ω) : f x ≤ f y + f x * mark B y := by
    by_cases hy : y ∈ B
    · rw [mark, ite_eq_left hy, mul_one]
      exact le_add_of_nonneg_left (hf y)
    · rw [mark, ite_eq_right hy, mul_zero, add_zero]
      exact hmin y hy
  have hΩ : (0 : ℝ) < Fintype.card Ω := by positivity
  rw [prob, Nat.card_eq_fintype_card, div_le_iff₀ hΩ] at hb
  rw [average, div_le_iff₀ hΩ] at hm
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun y _ => hpoint y
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_mark] at hsum
  apply le_of_mul_le_mul_left _ hΩ
  linarith only [hsum, hm, mul_le_mul_of_nonneg_left hb (hf x)]

/-- Select a colouring that avoids the biclique and has a small sixteenth
trace moment, then take its zero-colour graph. -/
theorem extract_graph (hu : uniformPairs χ) (ht : L < t)
    (hb : prob {ω | ¬ Colour.fits (χ ω) Set.univ 2 s L} ≤ 1/2)
    (hq : Fintype.card K ≤ M) :
    ∃ G : SimpleGraph (Fin M), (completeBipartiteGraph (Fin s) (Fin t)).Free G ∧
      ∃ dG : DecidableRel G.Adj, Matrix.trace ((@deviation _ _ G dG (Fintype.card K))^16) ≤
        18 * 16^16 * (M : ℝ)^9 / (Fintype.card K : ℝ)^8 := by
  have hs (ω : Ω) : (centre (χ ω)).IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    simp only [centre, Matrix.of_apply, eq_comm (a := j) (b := i), Finset.pair_comm j i]
  have hm := moment_bound hu (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at hm
  obtain ⟨ω, hω, htrace⟩ := good_min hb (fun x => trace_nonneg (hs x)) hm
  let G := graph (fun e => χ ω e = 0)
  have hf : (completeBipartiteGraph (Fin s) (Fin t)).Free G := by
    exact graph_free (avoid_group (not_not.mp hω) {0} (by simpa using ht))
  let dG : DecidableRel G.Adj := fun i j => by
    change Decidable (i ≠ j ∧ χ ω {i,j} = 0)
    infer_instance
  refine ⟨G, hf, dG, ?_⟩
  have he : @deviation _ _ G dG (Fintype.card K) = centre (χ ω) := by
    ext i j
    by_cases hij : i = j <;> simp [deviation, centre, G, graph, hij]
  rw [he]
  exact htrace.trans_eq (by ring)

end Thresholds.Off
