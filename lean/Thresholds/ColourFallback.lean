import Mathlib.FieldTheory.Finite.GaloisField
import Thresholds.ColourAmbient
import Thresholds.ColourTransfer
import Thresholds.ColourFull
import Thresholds.ColourCost

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Colour

open Filter Thresholds.Clean Thresholds.Geo

variable {d S : ℕ}

private theorem point_card (K : Type*) [Field K] [Fintype K] (S : ℕ) :
    Nat.card (Point K S 0) = Fintype.card K ^ S := by
  simp [Point, Nat.card_eq_fintype_card]

/-- The coefficient draw itself controls all edge lists, with no choice of a vertex subset. -/
theorem fallback_probability_of_budget {E : ℕ} (hd : 2 ≤ d) (hS : 2 ≤ S)
    (hE : E + budget d S S + 2 ≤ 4*d*S^2) :
    ∀ᶠ q : ℕ in atTop, ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq (Point K S 0)],
      Fintype.card K = q →
      let T := 4 * d * S ^ 2
      prob {G : Paint K (polyT K S 0 T) d |
        ¬ fits (paint (evaluation K (polyT K S 0 T)) G) Set.univ d S (T ^ S)} ≤
        (q : ℝ) ^ (-(E : ℝ) - 2) := by
  filter_upwards [fallback_cost_of_budget hE, eventually_ge_atTop (d - 1)] with q hcost hq
  intro K _ _ _ hcard
  subst q
  let T := 4 * d * S ^ 2
  have hT : S ≤ T := by
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) S).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4 * d))
  let : Finite (Paint K (polyT K S 0 T) d) := Module.finite_of_finite K
  obtain ⟨one, hone⟩ := full_one K S T
  have he := full_failure K hS hT
  rw [← prob_snd (α := PUnit.{1})] at he
  have ha := ambient (d := d) (S := S) (L := T ^ S) (b := S)
    (v := evaluation K (polyT K S 0 T)) (by omega) hq (point_card K S).le one hone
    (fun _ : PUnit.{1} => Set.univ)
    (r := (S : ℝ) * (T : ℝ) ^ S * (Fintype.card K : ℝ) ^ (-((T : ℝ) + 1)))
    (by positivity) (by simpa only [Set.preimage_ofPred_eq, Set.mem_univ, true_and] using he)
  dsimp only
  rw [← prob_snd (α := PUnit.{1})]
  refine (prob_mono ?_).trans (ha.trans hcost)
  exact fun _ hbad => ⟨Set.univ, Set.Subset.rfl, full_strong K hT, hbad⟩

theorem fallback_probability (hd : 2 ≤ d) (hS : 2 ≤ S) :
    ∀ᶠ q : ℕ in atTop, ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq (Point K S 0)],
      Fintype.card K = q →
      let T := 4 * d * S ^ 2
      prob {G : Paint K (polyT K S 0 T) d |
        ¬ fits (paint (evaluation K (polyT K S 0 T)) G) Set.univ d S (T ^ S)} ≤
        (q : ℝ) ^ (-((S : ℝ)^2) - 2) := by
  simpa only [Nat.cast_pow] using fallback_probability_of_budget hd hS (fallback_budget hd hS)

theorem field_of_size {q : ℕ} (h : IsPrimePow q) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = q := by
  obtain ⟨p,n,hp,hn,rfl⟩ := h
  have : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let : Fintype (GaloisField p n) := Fintype.ofFinite _
  exact ⟨GaloisField p n, inferInstance, inferInstance, by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']⟩

theorem fallback (hd : 2 ≤ d) (hS : 2 ≤ S) :
    ∀ᶠ q : ℕ in atTop, IsPrimePow q → possible (Fin q) d S ((4*d*S^2)^S) (q^S) := by
  classical
  filter_upwards [fallback_probability.{0} hd hS] with q hq
  intro hp
  obtain ⟨K,_,_,hc⟩ := field_of_size hp
  let T := 4 * d * S ^ 2
  let : Finite (Paint K (polyT K S 0 T) d) := Module.finite_of_finite K
  have h1 : (q : ℝ) ^ (-((S : ℝ)^2) - 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith [sq_nonneg (S : ℝ)])
  obtain ⟨G, hG⟩ := exists_outside ((hq K hc).trans_lt h1)
  have hfit : fits (paint (evaluation K (polyT K S 0 T)) G)
      Set.univ d S (T ^ S) := not_not.mp hG
  have h := fits_possible hfit
  rw [Set.ncard_univ, point_card, hc] at h
  exact possible_change (Fintype.equivFinOfCardEq hc) h

end Thresholds.Colour
end
