import Thresholds.TupleSum
import Thresholds.CleanTuples
import Thresholds.CleanProb

/-! From the flag count and the independent equations to the expected number
of circuits in the random vertex set. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Clean
open Module Finset

variable {K : Type*} [Field K] [Fintype K]
variable {l L B P D S J w : ℕ}
variable {H C : Functions K (Point K L B)} {G : Fin D → Functions K (Point K L B)}

private def spaceCost (l L B : ℕ) (v : ℕ × ℕ × ℕ) : ℝ :=
  Flag.mainExponent l v.1 v.2.1 v.2.2 + circuitEta l +
    (L : ℝ) * v.1 + (B : ℝ) * v.2.1

private def eventCost (l P D : ℕ) (v : ℕ × ℕ × ℕ) : ℝ :=
  - ((P : ℝ) + D) * ((l : ℝ) - 1) + P * ((v.2.2 : ℝ) - 1)

private theorem circuit_prob (h : Spaces H C) (hG : ∀ i, H ≤ G i)
    (P : ℕ) (a : Fin l → K) (t : Fin l → Point K L B) (v : ℕ × ℕ × ℕ)
    (ht : t ∈ stratum H a v) :
    prob (holds (points P C G) t) ≤ (Fintype.card K : ℝ) ^ eventCost l P D v := by
  obtain ⟨ht,rfl⟩ := ht
  apply tuple_bound P hG t ht.2.2.1
  have hdim := Flag.orth_dim ht.2.1.1 (rows (first K L B) t * rows (allRows K L B) t)
  exact hdim.symm.le.trans ((Nat.add_le_add_left (Submodule.finrank_mono
    (circuit_flag h ht).2.2) _).trans_eq (Nat.add_comm _ _))

/-- The chosen ambient size has exactly S more coordinates than equations. -/
theorem per_length (h : Spaces H C) (hG : ∀ i, H ≤ G i)
    (hP : P = lowerCuts J) (hD : D = S + w) (hL : L = cubicRows J + w)
    (hB : L + B = S + P + D) (hl : 4 ≤ l) (hq : 2 * l < Fintype.card K)
    [Fintype (outcome P C G)] :
    avg (fun ω => ((badTuples H (points P C G ω) l).ncard : ℝ)) ≤
      (Fintype.card K : ℝ) ^ S *
        ∑ v ∈ dimensionTriples l (cubicRows J + w), (Fintype.card K : ℝ) ^ tripleExponent S J w l v := by
  let q := (Fintype.card K : ℝ)
  have hq₀ : 0 < q := by unfold q; positivity
  have hh := tuple_sum (l := l) H (points P C G) (dimensionTriples l L)
    (fun v => q ^ spaceCost l L B v) (fun v => q ^ eventCost l P D v)
    (fun _ => by positivity) (fun _ _ ht => circuit_dims h hl ht)
    (fun v _ _ ha => stratum_count h hl hq ha v) (fun v _ a _ t ht => circuit_prob h hG P a t v ht)
  apply hh.trans
  rw [← hL, Finset.mul_sum]
  apply sum_le_sum
  intro v _
  have hc : ((coeffs K l).ncard : ℝ) ≤ q ^ (l - 1) := by
    unfold q
    exact_mod_cast coeffs_count K (by omega : 0 < l)
  apply (mul_le_mul_of_nonneg_right hc
    (show 0 ≤ q ^ spaceCost l L B v * q ^ eventCost l P D v by positivity)).trans
  change _ ≤ q ^ S * q ^ tripleExponent S J w l v
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hq₀,
    ← Real.rpow_add hq₀, ← Real.rpow_add hq₀]
  apply le_of_eq
  congr 1
  have hb : (B : ℝ) = ((S : ℝ) + P + D) - L := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show B + L = S + P + D by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ l)]
  dsimp only [tripleExponent, rawCircuit, spaceCost, Flag.mainExponent, eventCost]
  rw [hb,hL,hP,hD]
  push_cast
  ring

theorem expected_circuits (h : Spaces H C) (hG : ∀ i, H ≤ G i)
    (hP : P = lowerCuts J) (hD : D = S + w) (hL : L = cubicRows J + w)
    (hB : L + B = S + P + D) (hS : 32 ≤ S) (hJ : J ≤ S)
    (hw : 21 * Real.sqrt S ≤ w) (hq : 2 * S < Fintype.card K)
    [Fintype (outcome P C G)] :
    avg (badCount H J (points P C G)) ≤
      (Fintype.card K : ℝ) ^ S * (35 * (Fintype.card K : ℝ) ^ (-(113 / 100 : ℝ))) := by
  rw [avg_badCount]
  apply le_trans _ (mul_le_mul_of_nonneg_left (count_uniform hS hJ hw (FiniteField.isPrimePow_card K) hq) (by positivity))
  rw [normalisedCount, Finset.mul_sum]
  apply sum_le_sum
  intro l hl
  obtain ⟨hl,hJ'⟩ := mem_Icc.mp hl
  exact per_length h hG hP hD hL hB hl (by omega)

end Thresholds.Clean
end

