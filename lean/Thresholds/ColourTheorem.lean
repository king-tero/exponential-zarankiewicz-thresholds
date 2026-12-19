import Thresholds.ColourMain
import Thresholds.ColourSlice
import Thresholds.ColourRandom
import Thresholds.ColourFallback
import Thresholds.ColourLevel

/-! The three regimes of the simultaneous colouring theorem with one uniform size estimate. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Colour
open Filter Real Thresholds.Geo Thresholds.Clean

variable {d S q : ℕ}

def sizeOK (q S n : ℕ) : Prop :=
  |(n:ℝ) - (q:ℝ)^S| ≤ 2*(q:ℝ)^S / √(q:ℝ)

theorem exact_size (q S : ℕ) : sizeOK q S (q^S) := by
  unfold sizeOK
  rw [Nat.cast_pow, sub_self, abs_zero]
  positivity

/-- One can fix the vertices first. The probability here is only over the functional. -/
theorem main_vertices (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hd : 2 ≤ d) (hS : 32 ≤ S) (hw : extensionRows d S ≤ 4*S)
    (hq : 2*S < Fintype.card K)
    (hdq : d-1 ≤ Fintype.card K) (hbig : 6400 ≤ Fintype.card K) :
    let B := yCount S S
    let R := cubicRows S
    let w := extensionRows d S
    ∃ U : Set (Point K (R+w) B), sizeOK (Fintype.card K) S U.ncard ∧
      strong K (vertex K B R w) S U ∧
      prob {G : Paint K (MainEq K B R w) d |
        ¬ fits (paint (vertex K B R w) G) U d S (level d S)} ≤
        2 * (Fintype.card K:ℝ)^(-((S:ℝ)^2)-2) := by
  intro B R w
  let : Finite (Paint K (MainEq K B R w) d) := Module.finite_of_finite K
  have hv := (vertex_errors K hd hS hq).trans_lt (few_bad hbig)
  have hb := main_probability K hd hS hw (by omega) hdq
  obtain ⟨a,ha,hp'⟩ := good_slice (by positivity) hv hb
  obtain ⟨⟨U,hU,hc,hi⟩,hok⟩ := not_not.mp ha
  refine ⟨U,hc,hi,(prob_mono ?_).trans hp'⟩
  exact fun _ hx => ⟨hok,U,hU,hi,hx⟩

theorem main_possible (hd : 2 ≤ d) (hS : 32 ≤ S) (hw : extensionRows d S ≤ 4*S)
    (hp : IsPrimePow q) (hq : 2*S < q) (hdq : d-1 ≤ q) (hbig : 6400 ≤ q) :
    ∃ n : ℕ, sizeOK q S n ∧ possible (Fin q) d S (level d S) n := by
  classical
  obtain ⟨K,_,_,hc⟩ := field_of_size hp
  let : Finite (Paint K (MainEq K (yCount S S) (cubicRows S) (extensionRows d S)) d) :=
    Module.finite_of_finite K
  obtain ⟨U,hn,_,hg⟩ := main_vertices K hd hS hw
    (by rwa [hc]) (by rwa [hc]) (by rwa [hc])
  rw [hc] at hn hg
  obtain ⟨G,hG⟩ := exists_outside (hg.trans_lt (twice_small hp.two_le))
  exact ⟨U.ncard,hn,possible_change (Fintype.equivFinOfCardEq hc)
    (fits_possible (not_not.mp hG))⟩

theorem colouring_uniform (hd : 2 ≤ d) :
    ∀ᶠ q : ℕ in atTop, IsPrimePow q → ∀ S : ℕ, 2 ≤ S →
      ∃ n : ℕ, sizeOK q S n ∧ possible (Fin q) d S (level d S) n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_main hd)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (random_small hd)
  have hf : ∀ᶠ q : ℕ in atTop, ∀ S ∈ Finset.Ico 2 N, IsPrimePow q →
      possible (Fin q) d S ((4*d*S^2)^S) (q^S) :=
    (eventually_all_finset _).mpr fun _ h => fallback hd (Finset.mem_Ico.mp h).1
  filter_upwards [hf, eventually_ge_atTop 6400, eventually_ge_atTop (2*M),
    eventually_ge_atTop (d-1)] with q hsmall hbig hm hdq
  intro hp S hS
  by_cases hqs : q ≤ 2*S
  · exact ⟨q^S,exact_size q S,possible_mono (hM S (by omega) q hp.two_le hqs)
      le_rfl (level_lower hd hS)⟩
  by_cases hmain : 32 ≤ S ∧ extensionRows d S ≤ 4*S
  · exact main_possible hd hmain.1 hmain.2 hp (by omega) hdq hbig
  rw [level, ite_eq_right hmain]
  exact ⟨q^S,exact_size q S,hsmall S (Finset.mem_Ico.mpr
    ⟨hS,lt_of_not_ge (fun hn => hmain (hN S hn))⟩) hp⟩

/-- Theorem 3. The field size cutoff is independent of the list size. -/
theorem simultaneous_colouring (hd : 2 ≤ d) :
    (∃ C : ℝ, 0 < C ∧ (d = 2 → C = 84) ∧ ∀ S : ℕ, 2 ≤ S →
      4^S ≤ level d S ∧ (level d S : ℝ) ≤ graphScaleBase^S * 2^(C * √(S:ℝ))) ∧
    ∀ᶠ q : ℕ in atTop, IsPrimePow q → ∀ S : ℕ, 2 ≤ S →
      ∃ n : ℕ, |(n:ℝ) - (q:ℝ)^S| ≤ 2*(q:ℝ)^S / √(q:ℝ) ∧
        ∃ χ : Finset (Fin n) → Fin q, fits χ Set.univ d S (level d S) := by
  obtain ⟨C,hC,h2,h⟩ := level_upper hd
  exact ⟨⟨C,hC,h2,fun S hS => ⟨level_lower hd hS,h S hS⟩⟩,colouring_uniform hd⟩

end Thresholds.Colour

