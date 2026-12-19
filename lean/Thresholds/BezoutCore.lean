import Thresholds.BezoutDefs
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Bezout

theorem minimal_separator {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I s : Ideal R} (hs : s ∈ I.minimalPrimes) :
    ∃ b : R, b ∉ s ∧ ∀ p ∈ I.minimalPrimes, p ≠ s → b ∈ p := by
  classical
  let F := (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).toFinset
  have hF {p : Ideal R} : p ∈ F ↔ p ∈ I.minimalPrimes := Set.Finite.mem_toFinset _
  have hnot : ¬ (F.erase s).inf id ≤ s := by
    intro h
    obtain ⟨p, hp, hps⟩ := hs.1.1.inf_le'.mp h
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
    exact hne (le_antisymm hps (hs.2 (hF.mp hm).1 hps))
  obtain ⟨b, hb, hbs⟩ := SetLike.not_le_iff_exists.mp hnot
  refine ⟨b, hbs, fun p hp hne => ?_⟩
  exact (Finset.inf_le (f := id) (Finset.mem_erase.mpr ⟨hne, hF.mpr hp⟩)) hb

variable {K σ : Type*} [Field K] {I J s : Ideal (MvPolynomial σ K)}
  {S : Finset (Ideal (MvPolynomial σ K))}

theorem core_mono (h : I ≤ J) (S : Finset (Ideal (MvPolynomial σ K))) :
    core I S ≤ core J S := by
  apply le_sInf
  rintro p ⟨hp, t, ht, hpt⟩
  let : p.IsPrime := hp.1.1
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (h.trans hp.1.2)
  exact le_trans (sInf_le (show q ∈ relevant I S from ⟨hq, t, ht, hqp.trans hpt⟩)) hqp

theorem le_core (I : Ideal (MvPolynomial σ K)) (S : Finset (Ideal (MvPolynomial σ K))) :
    I ≤ core I S :=
  le_sInf fun _ hp => hp.1.1.2

theorem core_regular {b : MvPolynomial σ K} (hb : ∀ p ∈ relevant I S, b ∉ p)
    (f : MvPolynomial σ K) (h : b * f ∈ core I S) : f ∈ core I S := by
  apply Ideal.mem_sInf.mpr
  intro p hp
  exact (hp.1.1.1.mem_or_mem (Ideal.mem_sInf.mp h hp)).resolve_left (hb p hp)

theorem separator [Fintype σ] [DecidableEq (Ideal (MvPolynomial σ K))]
    (hS : (S : Set _) ⊆ J.minimalPrimes) (hs : s ∈ S) (h : s ∈ I.minimalPrimes) :
    core I S ≤ core I (S.erase s) ∧ core I S ≤ s ∧ ∃ b ∈ core I (S.erase s), b ∉ s := by
  refine ⟨sInf_le_sInf ?_, sInf_le (show s ∈ relevant I S from ⟨h, s, hs, le_rfl⟩), ?_⟩
  · rintro p ⟨hp, t, ht, hpt⟩
    exact ⟨hp, t, (Finset.mem_erase.mp ht).2, hpt⟩
  · obtain ⟨b, hbs, hb⟩ := minimal_separator h
    refine ⟨b, Ideal.mem_sInf.mpr ?_, hbs⟩
    rintro p ⟨hp, t, ht, hpt⟩
    apply hb p hp
    rintro rfl
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ht
    exact hne (le_antisymm ((hS hmem).2 (hS hs).1 hpt) hpt)

end Thresholds.Bezout
end
