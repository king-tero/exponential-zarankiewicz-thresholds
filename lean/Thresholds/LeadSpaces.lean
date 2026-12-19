import Thresholds.LeadDefs

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo
open MvPolynomial Thresholds.Clean
variable {K : Type*} [Field K] {B R w : ℕ} {f : Poly K (R + w) B}

/-- Doubling the fibre weight gives the full weight on the base coordinates,
and gives strictly less on terminal coordinates. -/
private theorem compare_weights (i : Block (R + w) B) :
    2 * fibreWt R w B i ≤ weight R w B i ∧
    (2 * fibreWt R w B i = weight R w B i → i ∈ Set.range (embed R w B)) := by
  rcases i with i | i
  · refine Fin.addCases ?_ ?_ i
    · intro j
      exact ⟨by simp [fibreWt, weight], fun _ => ⟨.inl j, rfl⟩⟩
    · intro j
      simp [fibreWt, weight]
  · exact ⟨by simp [fibreWt, weight], fun _ => ⟨.inr i, rfl⟩⟩

private theorem compare_monomial (m : Block (R + w) B →₀ ℕ) :
    2 * Finsupp.weight (fibreWt R w B) m ≤ Finsupp.weight (weight R w B) m ∧
    (2 * Finsupp.weight (fibreWt R w B) m = Finsupp.weight (weight R w B) m →
      ∀ i ∈ m.support, i ∈ Set.range (embed R w B)) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  have h : ∀ i ∈ m.support, 2 * (m i * fibreWt R w B i) ≤ m i * weight R w B i := by
    intro i _
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (compare_weights i).1
  refine ⟨Finset.sum_le_sum h, fun he i hi => (compare_weights i).2 ?_⟩
  have heq := (Finset.sum_eq_sum_iff_of_le h).mp he i hi
  rw [mul_left_comm] at heq
  exact mul_left_cancel₀ (Finsupp.mem_support_iff.mp hi) heq

private theorem lead_of_weight {d : ℕ} (h : weightedTotalDegree (weight R w B) f ≤ 2 * d) :
    weightedTotalDegree (fibreWt R w B) f ≤ d ∧
    rename (embed R w B) (lead K R w B d f) = weightedHomogeneousComponent (fibreWt R w B) d f := by
  have hm : ∀ m ∈ f.support, Finsupp.weight (weight R w B) m ≤ 2 * d :=
    fun _ hmem => (le_weightedTotalDegree _ hmem).trans h
  constructor
  · exact Finset.sup_le fun m hmem =>
      Nat.le_of_mul_le_mul_left ((compare_monomial m).1.trans (hm m hmem)) (by decide)
  · rw [lead, LinearMap.comp_apply, AlgHom.toLinearMap_apply, weightedHomogeneousComponent_apply,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hmem => ?_
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hle, he⟩ := compare_monomial m
    have hbase := he (le_antisymm hle (hd.symm ▸ hm m hs))
    have hc (a : K) : dropE K R w B (C a) = C a := by
      rw [dropE, aeval_C, algebraMap_eq]
    rw [monomial_eq, map_mul, map_mul, hc, rename_C]
    congr 1
    simp only [Finsupp.prod, map_prod, map_pow]
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨j, rfl⟩ := hbase i hi
    rw [dropE_embed, rename_X]

theorem lead_C (hf : f ∈ polyC K (R + w) B) :
    weightedTotalDegree (fibreWt R w B) f ≤ 5 ∧
    rename (embed R w B) (lead K R w B 5 f) = weightedHomogeneousComponent (fibreWt R w B) 5 f :=
  lead_of_weight (wdeg_C hf)

theorem lead_H (hf : f ∈ polyH K B (Fin.natAdd R : Fin w → Fin (R + w))) :
    weightedTotalDegree (fibreWt R w B) f ≤ 6 ∧
    rename (embed R w B) (lead K R w B 6 f) = weightedHomogeneousComponent (fibreWt R w B) 6 f :=
  lead_of_weight (wdeg_H hf)

end Thresholds.Geo

