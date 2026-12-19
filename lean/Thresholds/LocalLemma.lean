import Thresholds.Choices

/-! The symmetric local lemma for uniform finite probability spaces. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Sided

open Thresholds.Clean Thresholds.Geo

variable {Ω I : Type*} [Finite Ω] [Nonempty Ω]

private def clearOf (E : I → Set Ω) (J : Finset I) : Set Ω := {z | ∀ j ∈ J, z ∉ E j}

/-- Conditioning on avoiding a finite set of events increases the upper bound
on any one event by at most a factor of two. The inequality also holds when
the conditioning event has probability zero. -/
private theorem local_conditional {D : ℕ} (E : I → Set Ω) (N : I → Finset I)
    (hD : 0 < D) (hd : ∀ i, (N i).card ≤ D)
    (hp : ∀ i, 4 * (D : ℝ) * prob (E i) ≤ 1)
    (hi : ∀ i (J : Finset I), Disjoint J (N i) →
      prob (E i ∩ clearOf E J) = prob (E i) * prob (clearOf E J))
    (J : Finset I) (i : I) :
    2 * (D : ℝ) * prob (E i ∩ clearOf E J) ≤ prob (clearOf E J) := by
  classical
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  induction J using Finset.strongInductionOn generalizing i with
  | _ J ih =>
    let F := J \ N i
    have hsub : clearOf E J ⊆ clearOf E F :=
      fun _ hz j hj => hz j (Finset.mem_sdiff.mp hj).1
    have hclose : prob (clearOf E F) ≤ 2 * prob (clearOf E J) := by
      by_cases he : F = J
      · rw [he]
        linarith only [prob_nonneg (clearOf E J)]
      have hlt : F ⊂ J := ssubset_of_subset_of_ne Finset.sdiff_subset he
      have cover : ∀ z ∈ clearOf E F \ clearOf E J, ∃ j : N i, z ∈ E j ∩ clearOf E F := by
        rintro z ⟨hz, hbad⟩
        change ¬ ∀ j ∈ J, z ∉ E j at hbad
        push Not at hbad
        obtain ⟨j, hj, hzj⟩ := hbad
        have hjN : j ∈ N i := by
          by_contra h
          exact hz j (Finset.mem_sdiff.mpr ⟨hj, h⟩) hzj
        exact ⟨⟨j, hjN⟩, hzj, hz⟩
      have hm := prob_many _ (fun j : N i => E j ∩ clearOf E F)
        (r := prob (clearOf E F) / (2 * D)) cover
        (fun j => (le_div_iff₀' (by positivity)).mpr (ih F hlt j))
      rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hm
      have hhalf : prob (clearOf E F \ clearOf E J) ≤ prob (clearOf E F) / 2 := by
        refine hm.trans ?_
        calc
          _ ≤ (D : ℝ) * (prob (clearOf E F) / (2 * D)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd i))
              (div_nonneg (prob_nonneg _) (by positivity))
          _ = _ := by rw [← mul_div_assoc, mul_comm 2 (D : ℝ), mul_div_mul_left _ _ hD'.ne']
      have hsplit := prob_union (clearOf E J) (clearOf E F \ clearOf E J)
      rw [Set.union_sdiff_cancel hsub] at hsplit
      linarith only [hhalf, hsplit]
    have hbound : prob (E i ∩ clearOf E J) ≤ prob (E i) * prob (clearOf E F) := by
      rw [← hi i F Finset.sdiff_disjoint]
      exact prob_mono (Set.inter_subset_inter_right _ hsub)
    have hm := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2 * (D : ℝ))
    have hu := mul_le_mul_of_nonneg_right (hp i) (prob_nonneg (clearOf E F))
    linarith only [hm, hu, hclose]

theorem local_lemma [Finite I] {D : ℕ} (E : I → Set Ω) (N : I → Finset I)
    (hD : 0 < D) (hd : ∀ i, (N i).card ≤ D)
    (hp : ∀ i, 4 * (D : ℝ) * prob (E i) ≤ 1)
    (hi : ∀ i (J : Finset I), Disjoint J (N i) →
      prob (E i ∩ {z | ∀ j ∈ J, z ∉ E j}) =
        prob (E i) * prob {z | ∀ j ∈ J, z ∉ E j}) :
    ∃ z, ∀ i, z ∉ E i := by
  classical
  have hpos (J : Finset I) : 0 < prob (clearOf E J) := by
    induction J using Finset.induction_on with
    | empty =>
      have he : clearOf E ∅ = Set.univ := by ext; simp [clearOf]
      rw [he, prob, Set.ncard_univ, div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
      exact zero_lt_one
    | @insert i J _ ih =>
      have hsub : clearOf E J ⊆ clearOf E (insert i J) ∪ (E i ∩ clearOf E J) := by
        intro z hz
        by_cases he : z ∈ E i
        · exact Or.inr ⟨he, hz⟩
        left
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact he
        · exact hz j hj
      have hc := local_conditional E N hD hd hp hi J i
      have hD' : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
      have hm := mul_le_mul_of_nonneg_right hD' (prob_nonneg (E i ∩ clearOf E J))
      linarith only [ih, hc, hm, prob_split hsub]
  let _ := Fintype.ofFinite I
  have hne : (clearOf E Finset.univ).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro he
    have h := hpos Finset.univ
    simp [he, prob] at h
  obtain ⟨z, hz⟩ := hne
  exact ⟨z, fun i => hz i (Finset.mem_univ i)⟩

end Thresholds.Sided
