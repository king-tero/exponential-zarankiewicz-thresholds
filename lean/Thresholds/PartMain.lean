import Thresholds.PartAmbient
import Thresholds.AppFixed
import Thresholds.PartTransfer

/-! Fixing one retained set for all the part labels. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Partite

open Thresholds.Clean Thresholds.Geo Filter Real

variable {B R P S J w T d L : ℕ}

theorem spoilt_bound (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Fintype (MainEq K B R w)] (hq : 5 ≤ Fintype.card K) (hdq : d ≤ Fintype.card K)
    (hN : P+(S+S) = B+R) (hS : 2 ≤ S) (hSB : S ≤ B-P)
    (hT : 2*(B+R)^2 ≤ T) (hw : w = extra S T R) :
    prob {z : Colour.Attempt K B R P S w T × Ink K (MainEq K B R w) d |
      goodCone (AlgebraicClosure K) (S+S) z.1.1 ∧
        ∃ U : Set (Point K (R+w) B), U ⊆ solutions z.1.1 z.1.2.1 z.1.2.2 ∧
          Colour.strong K (Colour.vertex K B R w) J U ∧
          ¬ fits (paint (Colour.vertex K B R w) z.2) U S J ⌊width B R P w T⌋₊} ≤
      (Fintype.card K:ℝ)^cost d S (B+R+w) * Geo.failure (Fintype.card K) (B+R+w) w T := by
  let Z := Geo.Draw K B R S w T
  let G := Ink K (MainEq K B R w) d
  let C := Fin P → Aux K B R w
  let e : (Z × G) × C ≃ (C × Z) × G :=
    (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _).symm
  apply le_trans (prob_product e _ ∅
    (r := (Fintype.card K:ℝ)^cost d S (B+R+w) * Geo.failure (Fintype.card K) (B+R+w) w T)
    (by unfold Geo.failure; positivity) ?_)
  · simp [prob]
  intro c _
  by_cases hc : goodCone (AlgebraicClosure K) (S+S) c
  · obtain ⟨a,ha⟩ := Colour.main_one K B R w
    have hb : Nat.card (Point K (R+w) B) ≤ Fintype.card K ^ (B+R+w) := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
        Nat.card_eq_fintype_card, ← pow_add, show R+w+B = B+R+w by omega]
    refine (prob_mono (fun _ h => h.2)).trans ?_
    exact ambient hdq hb (Colour.vertex K B R w) a ha (fun z : Z => solutions c z.1 z.2)
      (by unfold Geo.failure; positivity) (Colour.main_failure c hq hN hc hS hSB hT hw)
  · refine (prob_mono (T := ∅) (fun _ h => (hc h.1).elim)).trans ?_
    simp only [prob, Set.ncard_empty, Nat.cast_zero, zero_div]
    unfold Geo.failure
    positivity

theorem charge (hd : 2 ≤ d) (hS : 32 ≤ S) (hJ : J ≤ S) (hw : extensionRows d S ≤ 2*S) :
    S^2 + cost d S (2*S + lowerCuts J + extensionRows d S) + 3 ≤ mainTarget d S := by
  obtain ⟨_,_,_,_,hM⟩ := construction_sizes hd hS hJ
  have hb : 2*S + lowerCuts J + extensionRows d S ≤ 5*S := by omega
  have hc := Nat.mul_le_mul_right S (Nat.mul_le_mul_right d hb)
  have h := Nat.mul_le_mul_right (S^2) (show 5*d+2 ≤ 8*d-4 by omega)
  rw [cost,mainTarget]
  linarith only [hc,h,show S+4 ≤ S^2 by nlinarith]


theorem part_draw (hd : 2 ≤ d) (hS : 32 ≤ S) (hj : 1 ≤ J) (hJ : J ≤ S)
    (hw : extensionRows d S ≤ 2*S) :
    ∀ᶠ q : ℕ in atTop, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K = q →
      let B := yCount S J
      let R := cubicRows J
      let w := extensionRows d S
      ∀ [Fintype (MainEq K B R w)],
      ∃ U : Set (Point K (R+w) B), Colour.sizeOK q S U.ncard ∧
        prob {G : Ink K (MainEq K B R w) d | ¬ fits (paint (Colour.vertex K B R w) G) U S J
          (App.flexLevel S J (mainTarget d S))} ≤ 2*(q:ℝ)^(-((S:ℝ)^2)-2) := by
  let B := yCount S J
  let R := cubicRows J
  let P := lowerCuts J
  let T := mainTarget d S
  let w := extensionRows d S
  filter_upwards [App.fixed_cost (b := 2*S + P + w) (w := w) (charge hd hS hJ hw),
    eventually_gt_atTop (2*S), eventually_ge_atTop d, eventually_ge_atTop 6400] with q hcost hq hdq hbig
  intro K _ _ _ hcard
  dsimp only
  intro _
  have hM : B + R = 2*S + P := by
    have h := yCount_sum hJ 0
    unfold B R P
    omega
  have he : w = extra S T R := by
    have hr : 0 < R := Nat.ceil_pos.mpr (by positivity)
    rw [extra,ite_eq_right hr.ne']
    rfl
  obtain ⟨_,hB,hT,_,_⟩ := construction_sizes hd hS hJ
  have hl : App.flexLevel S J T = ⌊width B R P w T⌋₊ := by
    rw [App.flexLevel,width,hM]
    rfl
  have hb := spoilt_bound (d := d) (B := B) (P := P) (J := J) (S := S) K (by omega)
    (by rwa [hcard]) (by omega) (by omega) hB (by rw [hM]; exact hT) he
  rw [← hl, hcard, hM] at hb
  have hv := Colour.vertex_errors_at K (T := T) hd hS hJ
    (extension_lower hd (by omega : 0 < S)) (by omega)
  have hv' := hv.trans_lt (Colour.few_bad (q := Fintype.card K) (by omega))
  obtain ⟨a,ha,hp'⟩ := Colour.good_slice (by positivity) hv' (hb.trans hcost)
  obtain ⟨⟨U,hU,hc,hi⟩,hok⟩ := not_not.mp ha
  rw [hcard] at hc
  rw [Nat.cast_pow] at hp'
  refine ⟨U,hc,(prob_mono ?_).trans hp'⟩
  exact fun _ hx => ⟨hok,U,hU,hi,hx⟩

theorem part_possible (hd : 2 ≤ d) (hS : 32 ≤ S) (hj : 1 ≤ J) (hJ : J ≤ S)
    (hw : extensionRows d S ≤ 2*S) :
    ∀ᶠ q : ℕ in atTop, q.Prime → ∀ k : ℕ, (∀ N, Colour.sizeOK q S N → k ≤ N) →
      possible (Fin q) d S J (App.flexLevel S J (mainTarget d S)) k := by
  filter_upwards [part_draw hd hS hj hJ hw] with q h
  intro hp k hk
  let K := ZMod q
  have : Fact q.Prime := ⟨hp⟩
  have hcard : Fintype.card K = q := ZMod.card q
  let : Fintype (MainEq K (yCount S J) (cubicRows J) (extensionRows d S)) := Fintype.ofFinite _
  obtain ⟨U,hc,hg⟩ := h K hcard
  obtain ⟨G,hG⟩ := exists_outside (hg.trans_lt (Colour.twice_small hp.two_le))
  exact restrict (not_not.mp hG) (hk _ hc) (Fintype.equivFinOfCardEq hcard)

end Thresholds.Partite
