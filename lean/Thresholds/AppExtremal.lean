import Thresholds.Ordinary
import Thresholds.AppEstimate
import Thresholds.AppGrouping
import Thresholds.AppRamsey

/-! The edge and diagonal Ramsey assertions of Corollary 4. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App

open Thresholds.Colour Filter Real

variable {n d S t h q : ℕ}

theorem root_growth (hS : 2 ≤ S) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/(S:ℝ))) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : 0 < 1/(S:ℝ))).comp tendsto_natCast_atTop_atTop

private theorem edge_transfer {H : Host n} (hh : 0 < h) (hq : 0 < q)
    (he : h * n.choose d ≤ q * edges H d) {ε : ℝ}
    (hl : (1 - ε*(d.factorial:ℝ)/h) * (n:ℝ)^((d:ℝ) - 1/(S:ℝ)) ≤
      (n.descFactorial d:ℝ) * ((q:ℝ)^(-(1:ℝ)) - 2*(q:ℝ)^(-((S^2:ℕ):ℝ)-2))) :
    ((h:ℝ)/d.factorial - ε)*(n:ℝ)^((d:ℝ)-1/(S:ℝ)) ≤ (edges H d:ℝ) := by
  have hf : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos _
  have he' : (h:ℝ) * (n.choose d:ℝ) ≤ (q:ℝ) * (edges H d:ℝ) := by exact_mod_cast he
  calc
    _ = ((h:ℝ)/d.factorial) * ((1 - ε*(d.factorial:ℝ)/h) *
        (n:ℝ)^((d:ℝ) - 1/(S:ℝ))) := by field_simp
    _ ≤ ((h:ℝ)/d.factorial) * ((n.descFactorial d:ℝ) * (q:ℝ)^(-(1:ℝ))) := by
      apply mul_le_mul_of_nonneg_left (hl.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ = ((h:ℝ) * (n.choose d:ℝ)) / q := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, rpow_neg_one]
      field_simp
    _ ≤ _ := (div_le_iff₀' (by positivity)).mpr he'


/-- The same host avoids every base with S edges. -/
theorem extremal_lower (hd : 2 ≤ d) (hS : 2 ≤ S) (hh : 0 < h)
    (ht : h^S * level d S < t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ H : Host n, avoids H d S t ∧
      ((h:ℝ)/d.factorial - ε)*(n:ℝ)^((d:ℝ)-1/(S:ℝ)) ≤ (edges H d:ℝ) := by
  have hf : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨δ,hδ,hu,Q,hq⟩ := copy_estimate d hS (by nlinarith : 1 ≤ S^2)
    (by positivity : 0 < ε * (d.factorial:ℝ)/h)
  obtain ⟨X,hX⟩ := exact_colouring hd hδ hu (max Q h)
  filter_upwards [hq, (root_growth hS).eventually (eventually_ge_atTop X),
    eventually_ge_atTop 1] with n hq' hn hn'
  obtain ⟨q,hp,hmax,hhi,hc⟩ := hX hn' hS hn
  obtain ⟨H,hH,hE⟩ := large_group hc hp.pos (le_of_max_le_right hmax) ht
  refine ⟨H,hH,edge_transfer hh hp.pos hE ?_⟩
  simpa only [Nat.cast_one] using hq' q (le_of_max_le_left hmax) hhi

/-- A colouring with k colours, with no monochromatic extension of any of the bases. -/
theorem diagonal_lower (hd : 2 ≤ d) (hS : 2 ≤ S) (hh : 0 < h)
    (ht : h^S * level d S < t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, (1-ε)*((h:ℝ)*k)^S ≤ n ∧ ramseyWitness k n d S t := by
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 (colouring_uniform hd)
  filter_upwards [ramsey_size hh hS Q he] with k hk
  obtain ⟨q,hp,hq,hu,h⟩ := hk
  obtain ⟨n,hn,hc⟩ := hQ q hq hp.isPrimePow S hS
  exact ⟨n,h n hn,ramsey_group hc hh hu ht⟩

end Thresholds.App

