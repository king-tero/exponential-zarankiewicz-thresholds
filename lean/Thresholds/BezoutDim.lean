import Thresholds.BezoutDefs
import Thresholds.BezoutCore
import Thresholds.QuadDimension
import Thresholds.Isolation

/-! A lower bound for the number of independent coordinates on each affine component. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Bezout
open MvPolynomial

variable {K σ : Type*} [Field K] [IsAlgClosed K] [Fintype σ]
  {I s : Ideal (MvPolynomial σ K)} {a : ℕ}

/-- At a point off the other components, every prime between the equations and
that point contains the chosen minimal prime. -/
private theorem point_on_component (hs : s ∈ I.minimalPrimes) :
    ∃ x : σ → K, I ≤ pointIdeal x ∧
      ∀ q : Ideal (MvPolynomial σ K), q.IsPrime → I ≤ q → q ≤ pointIdeal x → s ≤ q := by
  obtain ⟨b, hb, hother⟩ := minimal_separator hs
  have : s.IsPrime := hs.1.1
  have hn : b ∉ vanishingIdeal K (zeroLocus K s) := by
    rwa [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  rw [mem_vanishingIdeal_iff] at hn
  push Not at hn
  obtain ⟨x, hx, hbx⟩ := hn
  have hm : s ≤ pointIdeal x := by
    intro f hf
    rw [mem_pointIdeal, ← aeval_eq_eval]
    exact mem_zeroLocus_iff.mp hx f hf
  refine ⟨x, hs.1.2.trans hm, ?_⟩
  intro q hq hIq hqm
  obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le hIq
  by_cases he : p = s
  · exact he ▸ hpq
  rw [aeval_eq_eval] at hbx
  exact (hbx (mem_pointIdeal.mp (hqm (hpq (hother p hp he))))).elim

omit [IsAlgClosed K] in
private theorem quotient_height (hg : generated I a) {x : σ → K} (hm : I ≤ pointIdeal x) :
    ((Fintype.card σ - a : ℕ) : ℕ∞) ≤ ((pointIdeal x).map (Ideal.Quotient.mk I)).height := by
  obtain ⟨G, hG, rfl⟩ := hg
  rw [ENat.natCast_sub, tsub_le_iff_right]
  have h := Ideal.height_le_height_add_encard_of_subset (G : Set (MvPolynomial σ K))
    (Ideal.span_le.mp hm)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact (card_le_height_pointIdeal x).trans (h.trans (add_le_add le_rfl (Nat.cast_le.mpr hG)))

/-- A chain below the chosen point in the quotient by the equations pulls back
to a chain above the chosen component. -/
theorem min_coords (hg : generated I a) (hs : s ∈ I.minimalPrimes) :
    ∃ c : Fin (Fintype.card σ - a) → σ,
      AlgebraicIndependent K (fun i => Ideal.Quotient.mk s (X (c i))) := by
  obtain ⟨x, hm, hlocal⟩ := point_on_component hs
  let m : PrimeSpectrum (MvPolynomial σ K ⧸ I) :=
    ⟨(pointIdeal x).map (Ideal.Quotient.mk I), Ideal.isPrime_map_quotientMk_of_isPrime hm⟩
  have hheight : ((Fintype.card σ - a : ℕ) : ℕ∞) ≤ Order.height m := by
    rw [← PrimeSpectrum.height_eq_orderHeight]
    exact quotient_height hg hm
  obtain ⟨T, hlast, hlen⟩ := Order.exists_series_of_le_height m hheight
  rw [← hlen]
  refine Quad.chain_coords T hs.1.1 ?_
  refine hlocal _ (Ideal.comap_isPrime _ _) (Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap _)) ?_
  have hle : T.head.asIdeal ≤ (pointIdeal x).map (Ideal.Quotient.mk I) :=
    T.head_le_last.trans_eq hlast
  refine (Ideal.comap_mono hle).trans_eq ?_
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_of_le_left hm]

end Thresholds.Bezout
