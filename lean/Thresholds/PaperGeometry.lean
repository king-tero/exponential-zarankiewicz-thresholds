import Thresholds.Intersection
import Thresholds.IsolationCriterion
/-! The two geometric lemmas and the local obstruction with explicit dimension tests. -/

set_option autoImplicit false
set_option warningAsError true

open MvPolynomial Thresholds Thresholds.Geo
namespace Thresholds.Paper
open Thresholds.Clean
private theorem dim_floor {L σ : Type*} [Field L] [Fintype σ]
    {I p : Ideal (MvPolynomial σ L)} (hp : p ∈ I.minimalPrimes) :
    (Geo.dim p : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ L ⧸ I) := by
  have hpr := hp.1.1
  obtain ⟨_, h⟩ := Geo.coords hpr
  exact (Quad.krullDim_of_independent h).trans
    (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hp.1.2))

theorem good_iff_exact {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    {B R P N w : ℕ} (hN : P+N=B+R) (c : Fin P → Aux K B R w) :
    goodCone L N c ↔ ringKrullDim (Poly L R B ⧸ cone L c) = N := by
  constructor
  · intro h
    apply le_antisymm
    · unfold ringKrullDim Order.krullDim
      apply iSup_le
      intro s
      have hq : cone L c ≤ s.head.asIdeal.comap (Ideal.Quotient.mk (cone L c)) :=
        Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap _)
      obtain ⟨p,hp,hpq⟩ := Ideal.exists_minimalPrimes_le hq
      obtain ⟨_, hx⟩ := Quad.chain_coords s hp.1.1 hpq
      exact Nat.cast_le.mpr ((Geo.le_dim hx).trans (h p hp))
    · have h0 : cone L c ≤ pointIdeal (0 : Block R B → L) := by
        unfold cone
        apply span_range_le_pointIdeal_iff.mpr
        intro j
        rw [auxForm, lead_map]
        simpa using eval_weighted (lead_homogeneous (d := 5) (map (algebraMap K L) (c j).val))
          (0 : Block R B → L) 0
      obtain ⟨p,hp,_⟩ := Ideal.exists_minimalPrimes_le h0
      have hb := dimension_of_cuts (fun i : Fin P => auxForm L i (c i)) hp
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hb
      exact le_trans (Nat.cast_le.mpr (show N ≤ Geo.dim p by omega)) (dim_floor hp)
  · intro h p hp
    exact Nat.cast_le.mp ((dim_floor hp).trans_eq h)

theorem aux_thesis {K : Type*} [Field K] [Fintype K] {B R P N : ℕ} (w : ℕ)
    (hN : P+N=B+R) (hr : P ≤ R) (hb : P ≤ B) :
    Clean.prob {c : Fin P → Aux K B R w |
      ringKrullDim (Poly (AlgebraicClosure K) R B ⧸ cone (AlgebraicClosure K) c) ≠ N} ≤
      (P : ℝ) * 2^P * (Fintype.card K : ℝ)^(-((B-P+1 : ℕ) : ℝ)) := by
  simpa only [good_iff_exact hN, ne_eq] using aux_failure K (AlgebraicClosure K) w hN hr hb

theorem rank_union {L σ ι : Type*} [Field L] [IsAlgClosed L] [Fintype σ] {u : ℕ}
    (p : ι → Ideal (MvPolynomial σ L)) (hp : ∀ i, (p i).IsPrime)
    (hd : ∀ i, (u : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ L ⧸ p i)) :
    let V := ⋃ i, zeroLocus L (p i)
    Set.finrank L V * (u + 1) ≤ 2 * Set.finrank L (Set.range (Quad.mon V)) := by
  apply Quad.quadratic_rank_of_krullDim
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  refine ⟨_, Set.subset_iUnion (fun j => zeroLocus L (p j)) i, hi, ?_⟩
  have hpr := hp i
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (p i)]
  exact ⟨hpr,hd i⟩

theorem barrier_literal {K : Type*} [Field K] [Fintype K] {b s N : ℕ}
    (hs : 4 ≤ s) (hb : s ≤ b) (hN : 2*(s-1)*(Fintype.card K)^(s-2) < N)
    (p : Fin b → K) (w : Fin b → ℝ) (d : Fin (b-s) → ℝ)
    (f : Fin (b-s) → MvPolynomial (Fin b) K) (z : Fin N → MvPolynomial (Fin b) K)
    (hw : ∀ j, 0 < w j) (hd : ∀ i, 0 < d i)
    (hf : ∀ i, eval p (f i) = 0) (hz : ∀ i, eval p (z i) = 0)
    (hfd : ∀ i, weightBound w (f i) (d i)) (hzd : ∀ i, weightBound w (z i) 1)
    (hi : ∀ T : Finset (Fin N), T.card = s →
      pointIdeal (algebraMap K (AlgebraicClosure K) ∘ p) ∈
        (Ideal.span (Set.range (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) ∘
          selectedFamily f z T))).minimalPrimes) :
    (2 : ℝ)^(s-1) ≤ (∏ i, d i) / (∏ j, w j) := by
  refine local_product_barrier hs (by simp [Nat.sub_add_cancel hb]) hN hw hd hf hz hfd hzd ?_
  intro T hT
  refine (geometric_iff_minimal ?_).mpr (hi T hT)
  rintro (i|i)
  · exact hf i
  · exact hz i

theorem intersection_exact {K : Type*} [Field K] [Fintype K] {B R P N w S T : ℕ}
    (c : Fin P → Aux K B R w)
    (hq : 5 ≤ Fintype.card K) (hN : P+N=B+R)
    (hd : ringKrullDim (Poly (AlgebraicClosure K) R B ⧸ cone (AlgebraicClosure K) c) = N)
    (hS : 2 ≤ S) (hSB : S ≤ B-P) (hT : 2*(B+R)^2 ≤ T)
    (hw : w = (if R = 0 then ⌈√(6 * (T : ℝ) / S)⌉₊ else 2*⌈√(6 * (T : ℝ) / S)⌉₊) +
        ⌈√(√(24 * (T : ℝ)))⌉₊) :
    let q := (Fintype.card K : ℝ)
    let b := B+R+w
    let D := ∏ i ∈ Finset.Icc 1 w, (terminalDegree T i : ℝ)
    let Z (z : Draw K B R N w T) := locus (AlgebraicClosure K) c z.1 z.2
    Clean.prob {z : Draw K B R N w T | ¬ (Z z).Finite} ≤
      q^(-(2*(T : ℝ))) + (b : ℝ) * 4^b * D * q^(-(T : ℝ)) ∧
    ∀ z : Draw K B R N w T, (Z z).Finite →
      ((Z z).ncard : ℝ) ≤ 2^b*(3/2)^R*(5/6)^P*D := by
  simpa only [Geo.failure, width, degreeProduct, Nat.cast_prod] using
    Geo.intersection (AlgebraicClosure K) hq hN ((good_iff_exact hN c).mpr hd) hS hSB hT hw

end Thresholds.Paper
