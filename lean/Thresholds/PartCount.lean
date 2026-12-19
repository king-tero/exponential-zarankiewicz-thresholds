import Thresholds.PartLabel
import Thresholds.PartMany
import Thresholds.PartSample
import Thresholds.PartBounds
import Thresholds.MultiOrder

/-! Counting prescribed multipartite patterns at the class-size threshold. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Partite

open Thresholds.Clean Thresholds.Geo Filter Real

variable {d S J t h : ℕ} {X : Type*} [Finite X] {F : Finset (Finset X)}

theorem samples (hd : 2 ≤ d) (hS : 32 ≤ S) (hj : 1 ≤ J) (hJ : J ≤ S)
    (hw : extensionRows d S ≤ 2*S) (w : F → Fin d → X)
    (he : F.card ≤ S^2) (hh : 0 < h) (ht : h^S * level d S J < t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ R : (Fin d → Fin k) → Prop, avoids R S J t ∧
      ((h:ℝ)^F.card-ε) * (k : ℝ)^((Nat.card X : ℝ) - (F.card : ℝ)/S) ≤
        (occurrences w R : ℝ) := by
  classical
  rw [level,ite_eq_left (And.intro hS hw)] at ht
  apply occurrences_limit w (by omega) he hh _ hε
  filter_upwards [part_draw hd hS hj hJ hw] with q H
  intro hp hpow hq k hk
  let K := ZMod q
  have : Fact q.Prime := ⟨hp⟩
  have hcard : Fintype.card K = q := ZMod.card q
  let : Fintype X := Fintype.ofFinite X
  let : Fintype (MainEq K (yCount S J) (cubicRows J) (extensionRows d S)) := Fintype.ofFinite _
  obtain ⟨U,hc,hg⟩ := H K hcard
  let _ := Fintype.ofFinite U
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := U)
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hk _ hc)
  let a := f.trans (Function.Embedding.subtype U)
  obtain ⟨C,hs,_,hC⟩ := Set.exists_subsuperset_card_eq (Set.subset_univ ({0} : Set K))
    (by simpa using (show 1 ≤ h from hh) : ({0} : Set K).ncard ≤ h)
    (by simpa [hcard] using hq : h ≤ (Set.univ : Set K).ncard)
  obtain ⟨G,hG,hm⟩ := many (Colour.vertex K (yCount S J) (cubicRows J) (extensionRows d S))
    a w C (hs (Set.mem_singleton _)) (by rw [hC,Fintype.card_coe,hcard]; exact hpow)
    _ (Colour.twice_small hp.two_le) hg
  refine ⟨_,avoid_group (pull (not_not.mp hG) a (fun i => (f i).property)) C ?_,?_⟩
  · rwa [hC]
  · rw [hC,hcard,Fintype.card_coe, ← Nat.card_eq_fintype_card (α := X)] at hm
    exact hm


theorem partite_counting (hd : 2 ≤ d) (hS : 32 ≤ S) (hj : 1 ≤ J) (hJ : J ≤ S)
    (hw : extensionRows d S ≤ 2*S) (hF : partite F d) (he : F.card ≤ S^2)
    (hh : 0 < h) (ht : h^S * level d S J < t)
    {ε : ℝ} (hε : 0 < ε) :
    let p := (Nat.card X : ℝ) - (F.card : ℝ)/S
    ∀ᶠ n : ℕ in atTop, ∃ H : App.Host n, (∀ e, H e → e.card = d) ∧ free H d S J t ∧
      ((h:ℝ)^F.card * (d:ℝ)^(-p) / (App.automorphisms (Multi.labelled F):ℝ) - ε) * (n:ℝ)^p ≤
        (App.copies (Multi.labelled F) H:ℝ) := by
  intro p
  obtain ⟨π',w,hπ⟩ := hF
  have ha : (0:ℝ) < App.automorphisms (Multi.labelled F) :=
    Nat.cast_pos.mpr (App.automorphisms_pos _)
  obtain ⟨η,hη,hN⟩ := floor_scale (p := p) hd (pow_pos (Nat.cast_pos.mpr hh : (0:ℝ) < h) F.card)
    (mul_pos hε ha)
  have hlim := floor_growth d hd
  have hP := samples hd hS hj hJ hw w he hh ht hη
  filter_upwards [hN, hlim.eventually hP,hlim.eventually (eventually_gt_atTop 0)]
    with n hn hp hk
  obtain ⟨R,hR,hl⟩ := hp
  obtain ⟨e⟩ : Nonempty (Fin d × Fin (n/d) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,mul_comm]
      exact Nat.div_mul_le_self _ _)
  refine ⟨imageHost e R,uniform e R,fun F hF hu hB =>
    excludes e hR hd hk (by omega) (by omega) F hF hu hB,?_⟩
  apply (mul_le_mul_iff_left₀ ha).mp
  rw [← Nat.cast_mul,App.copies_mul,Multi.labelled_count,mul_right_comm,sub_mul,
    div_mul_cancel₀ _ ha.ne']
  exact hn.trans (hl.trans (Nat.cast_le.mpr (occurrence_le hπ e R)))

end Thresholds.Partite

