import Thresholds.AppAvailability
import Thresholds.AppCounting
import Thresholds.AppDensity
import Thresholds.AppPaletteCount

/-! With a growing number of retained colours there is no restriction
on the number of edges of the fixed counted pattern. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Filter

variable {d S v : ℕ}

theorem growing_palette (hd : 2 ≤ d) (hs : 2 ≤ S)
    (F : Finset (Finset (Fin v))) (hf : ∀ e ∈ F, e.card = d)
    {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℕ, ∀ᶠ n : ℕ in atTop, ∀ h t : ℕ, H ≤ h → h^S ≤ n → h^S * Colour.level d S < t →
      ∃ G : Host n, (∀ e, G e → e.card = d) ∧ avoids G d S t ∧
        (1/(automorphisms F:ℝ)-ε)*(h:ℝ)^F.card*(n:ℝ)^((v:ℝ)-(F.card:ℝ)/S) ≤
          (copies F G:ℝ) := by
  have ha : (0:ℝ) < automorphisms F := Nat.cast_pos.mpr (automorphisms_pos _)
  obtain ⟨H,hH,hn⟩ := palette_sizes v F.card hs (ordinary_available hd hs) (mul_pos he ha)
  refine ⟨H,?_⟩
  filter_upwards [hn] with n hn'
  intro h t hh hk ht
  obtain ⟨q,hq,hp,hc⟩ := hn' h hh hk
  obtain ⟨G,hG,hg⟩ := prune_ordinary hp F (hH.trans hh) hq ht
  refine ⟨fun e => e.card = d ∧ G e,fun _ h => h.1,?_,?_⟩
  · intro E hi hu
    refine (Set.ncard_le_ncard ?_).trans_lt (hG E hi hu)
    exact fun _ h => ⟨h.1,fun i => (h.2 i).2⟩
  rw [restrict_copies F hf, ← mul_le_mul_iff_left₀ ha, ← Nat.cast_mul, copies_mul]
  refine le_trans (le_of_eq ?_) (hc _ hg)
  field_simp

theorem growing_lower (hd : 2 ≤ d) (hs : 2 ≤ S)
    (F : Finset (Finset (Fin v))) (hf : ∀ e ∈ F, e.card = d) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, T ≤ t → t ≤ n →
      ∃ G : Host n, (∀ e, G e → e.card = d) ∧ avoids G d S t ∧
        c * (t:ℝ)^((F.card:ℝ)/S) * (n:ℝ)^((v:ℝ)-(F.card:ℝ)/S) ≤ (copies F G:ℝ) := by
  let b := 1/(automorphisms F:ℝ)
  have hb : 0 < b := one_div_pos.mpr (Nat.cast_pos.mpr (automorphisms_pos _))
  obtain ⟨H,hH⟩ := growing_palette hd hs F hf (half_pos hb)
  obtain ⟨c,hc,T,hT⟩ := density_choice hd hs (Colour.level d S) H F.card
  have hb' := sub_pos.mpr (half_lt_self hb)
  refine ⟨(b-b/2)*c,mul_pos hb' hc,T,?_⟩
  filter_upwards [hH] with n hn
  intro t ht htn
  obtain ⟨h,hh,hk,hl,hc'⟩ := hT ht htn
  obtain ⟨G,hG,hg,hbnd⟩ := hn h t hh (hk.trans (Nat.div_le_self _ _)) hl
  refine ⟨G,hG,hg,le_trans ?_ hbnd⟩
  rw [mul_assoc (b-b/2) c]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' hb'.le) (by positivity)

end Thresholds.App

