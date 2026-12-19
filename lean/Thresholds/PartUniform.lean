import Thresholds.AppGrowing
import Thresholds.PartCount

/-! The multiplier may vary with n. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Partite

open Filter
variable {d S J : ℕ} {X : Type*} [Finite X] {F : Finset (Finset X)}

theorem samples_uniform (hd : 2 ≤ d) (hS : 32 ≤ S) (hj : 1 ≤ J) (hJ : J ≤ S)
    (hw : extensionRows d S ≤ 2*S) (w : F → Fin d → X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ᶠ k : ℕ in atTop, ∀ h t : ℕ, 0 < h → h^S ≤ k → h^S * level d S J < t →
      (F.card ≤ S^2 ∨ H ≤ h) →
      ∃ R : (Fin d → Fin k) → Prop, avoids R S J t ∧
        (1-ε) * (h:ℝ)^F.card * (k:ℝ)^((Nat.card X:ℝ) - (F.card:ℝ)/S) ≤
          (occurrences w R:ℝ) := by
  obtain ⟨H,hH,hk⟩ := App.palette_sizes (Nat.card X) F.card (by omega)
    (App.parts_available hd hS hj hJ hw) hε
  have hsmall : ∀ᶠ k : ℕ in atTop, ∀ h ∈ Finset.Ico 1 H, F.card ≤ S^2 →
      ∃ R : (Fin d → Fin k) → Prop, avoids R S J (h^S * level d S J+1) ∧
        ((h:ℝ)^F.card-ε) * (k:ℝ)^((Nat.card X:ℝ) - (F.card:ℝ)/S) ≤
          (occurrences w R:ℝ) := by
    refine (eventually_all_finset _).mpr ?_
    intro h hh
    by_cases he : F.card ≤ S^2
    · filter_upwards [samples hd hS hj hJ hw w he
        (show 0 < h from (Finset.mem_Ico.mp hh).1) (Nat.lt_succ_self _) hε] with k hk'
      exact fun _ => hk'
    · exact Eventually.of_forall fun _ hx => (he hx).elim
  refine ⟨H,?_⟩
  filter_upwards [hsmall,hk] with k hs hk'
  intro h t hh hle ht hor
  by_cases hlarge : H ≤ h
  · obtain ⟨q,hq,hp,hc⟩ := hk' h hlarge hle
    obtain ⟨R,hR,hl⟩ := prune_parts hp w (hH.trans hlarge) hq ht
    exact ⟨R,hR,hc _ hl⟩
  obtain ⟨R,hR,hl⟩ := hs h (Finset.mem_Ico.mpr ⟨hh,by omega⟩) (hor.resolve_right hlarge)
  refine ⟨R,fun p E hi hs' => (hR p E hi hs').trans_le ht,le_trans ?_ hl⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sub_mul,one_mul]
  exact sub_le_sub_left (le_mul_of_one_le_right hε.le (one_le_pow₀
    (by exact_mod_cast (show 1 ≤ h from hh)))) _


theorem counting_uniform (hd : 2 ≤ d) (hS : 32 ≤ S) (hj : 1 ≤ J) (hJ : J ≤ S)
    (hw : extensionRows d S ≤ 2*S) (hF : partite F d) {ε : ℝ} (hε : 0 < ε) :
    let p := (Nat.card X:ℝ) - (F.card:ℝ)/S
    ∃ B : ℕ, ∀ᶠ n : ℕ in atTop, ∀ h t : ℕ, 0 < h → h^S ≤ n/d → h^S * level d S J < t →
      (F.card ≤ S^2 ∨ B ≤ h) →
      ∃ G : App.Host n, (∀ e, G e → e.card = d) ∧ free G d S J t ∧
        ((d:ℝ)^(-p) / (App.automorphisms (Multi.labelled F):ℝ) - ε) * (h:ℝ)^F.card * (n:ℝ)^p ≤
          (App.copies (Multi.labelled F) G:ℝ) := by
  intro p
  obtain ⟨π,w,hπ⟩ := hF
  have ha : (0:ℝ) < App.automorphisms (Multi.labelled F) :=
    Nat.cast_pos.mpr (App.automorphisms_pos _)
  obtain ⟨η,hη,hN⟩ := floor_scale (p := p) hd zero_lt_one (mul_pos hε ha)
  obtain ⟨B,hB⟩ := samples_uniform hd hS hj hJ hw w hη
  have hlim := floor_growth d hd
  refine ⟨B,?_⟩
  filter_upwards [hN, hlim.eventually hB,hlim.eventually (eventually_gt_atTop 0)]
    with n hn hp hk
  intro h t hh hle ht hor
  obtain ⟨R,hR,hl⟩ := hp h t hh hle ht hor
  obtain ⟨e⟩ : Nonempty (Fin d × Fin (n/d) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,mul_comm]
      exact Nat.div_mul_le_self _ _)
  refine ⟨imageHost e R,uniform e R,fun F hF hu hB =>
    excludes e hR hd hk (by omega) (by omega) F hF hu hB,?_⟩
  apply (mul_le_mul_iff_left₀ ha).mp
  rw [← Nat.cast_mul,App.copies_mul,Multi.labelled_count]
  refine le_trans ?_ (hl.trans (Nat.cast_le.mpr (occurrence_le hπ e R)))
  rw [one_mul] at hn
  calc
    _ = ((d:ℝ)^(-p) - ε * (App.automorphisms (Multi.labelled F):ℝ)) * (n:ℝ)^p *
          (h:ℝ)^F.card := by field_simp
    _ ≤ _ := by
      rw [mul_right_comm (1-η)]
      exact mul_le_mul_of_nonneg_right hn (by positivity)

end Thresholds.Partite

