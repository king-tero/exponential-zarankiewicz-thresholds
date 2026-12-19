import Thresholds.Systems
import Thresholds.LeadBilinear

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo
open MvPolynomial Thresholds.Clean

theorem dimension_of_cuts {L σ ι : Type*} [Field L] [IsAlgClosed L] [Fintype σ] [Fintype ι]
    (f : ι → MvPolynomial σ L) {p : Ideal (MvPolynomial σ L)}
    (hp : p ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    Fintype.card σ - Fintype.card ι ≤ dim p := by
  classical
  have hg : Bezout.generated (Ideal.span (Set.range f)) (Fintype.card ι) :=
    ⟨Finset.univ.image f, Finset.card_image_le.trans_eq Finset.card_univ, by simp⟩
  obtain ⟨_, hc⟩ := Bezout.min_coords hg hp
  exact le_dim hc

variable {B R P N : ℕ}

theorem aux_failure (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] [IsAlgClosed L]
    (w : ℕ) (hN : P + N = B + R) (hP : P ≤ R) (hB : P ≤ B) :
    Clean.prob {c : Fin P → Aux K B R w | ¬ goodCone L N c} ≤
      (P : ℝ) * 2 ^ P * (Fintype.card K : ℝ) ^ (-((B - P + 1 : ℕ) : ℝ)) := by
  classical
  let : Finite (Aux K B R w) := Module.finite_of_finite K
  let : Fintype (Aux K B R w) := Fintype.ofFinite _
  rw [mul_assoc]
  refine (prob_mono ?_).trans (trace_one (A := fun _ => Aux K B R w)
    (g := auxForm L) (I := ⊥) (D := B + R) (n := P) ?_ (by positivity) (by positivity) ?_ ?_)
  · intro c hc
    change ¬ goodCone L N c at hc
    unfold goodCone at hc
    push Not at hc
    obtain ⟨p, hp, hdim⟩ := hc
    refine ⟨p, ?_, by omega⟩
    rw [stage, sup_of_le_right bot_le]
    exact hp
  · intro p _
    simpa [Fintype.card_sum, Nat.add_comm] using dim_le p
  · intro i hi y
    rw [stage, sup_of_le_right bot_le]
    have hd (j : Fin i) : (auxForm L j (y j)).totalDegree ≤ 2 := by
      rw [auxForm, lead_map]
      exact lead_degree (R := R) (w := w) (d := 5) _
    have hb := Bezout.bezout_components (fun j : Fin i => auxForm L j (y j))
      (fun _ => 2) (fun _ => by decide) hd
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
    exact_mod_cast hb.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hi.le)
  · intro i hi y p hp
    rw [stage, sup_of_le_right bot_le] at hp
    have hd := dimension_of_cuts (fun j : Fin i => auxForm L j (y j)) hp
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hd
    obtain ⟨hidx, hz⟩ := bilinear_coords hp.1.1 hP hB (by omega)
    exact bilinear_bound K w hp.1.1 hidx hz

end Thresholds.Geo
end
