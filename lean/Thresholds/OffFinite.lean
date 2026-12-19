import Thresholds.ColourTheorem
import Thresholds.OffExtract

/-! A graph with a small centred trace at every sufficiently large prime power. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Off

open Filter Module Real Thresholds.Clean Thresholds.Colour

variable {q M s t L : ℕ}

def controlled (q M s t : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin M), (completeBipartiteGraph (Fin s) (Fin t)).Free G ∧
    ∃ dG : DecidableRel G.Adj, Matrix.trace ((@deviation _ _ G dG q)^16) ≤
      18 * 16^16 * (M : ℝ)^9 / (q : ℝ)^8

private theorem choose_graph {K X H : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Finite X] [DecidableEq X] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    (v : X → Dual K H) {U : Set X} (hU : strong K v 16 U)
    (hM : M ≤ U.ncard) (hq : Fintype.card K ≤ M) (ht : L < t)
    (hp : prob {G : Paint K H 2 | ¬ fits (paint v G) U 2 s L} ≤ 1/2) :
    controlled (Fintype.card K) M s t := by
  let : Fintype U := Fintype.ofFinite _
  obtain ⟨e⟩ : Nonempty (Fin M ↪ U) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hM)
  let a := e.trans (Function.Embedding.subtype (· ∈ U))
  have ha (i : Fin M) : a i ∈ U := (e i).property
  let : Finite (Paint K H 2) := Module.finite_of_finite K
  let : Fintype (Paint K H 2) := Fintype.ofFinite _
  refine extract_graph (s := s) (paint_uniform hU a ha) ht ((Geo.prob_mono ?_).trans hp) hq
  exact fun _ hg h => hg (fits_embedding h a ha le_rfl)

private theorem small_failure (hq : 2 ≤ q) :
    2 * (q : ℝ)^(-((s : ℝ)^2)-2) ≤ 1/2 := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq
  calc
    _ ≤ 2 * (q : ℝ) ^ (-(2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith [sq_nonneg (s : ℝ)])
    _ ≤ _ := by
      rw [rpow_neg (by linarith : 0 ≤ (q:ℝ)), rpow_two, ← div_eq_mul_inv,
        div_le_iff₀ (by positivity : 0 < (q : ℝ) ^ 2)]
      nlinarith


private theorem enough_vertices {N : ℕ} (hq : 16 ≤ q) (h : sizeOK q s N)
    (hM : 2*M ≤ q^s) : M ≤ N := by
  have hr : 4 ≤ √(q:ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hq)
  have h1 : 2*(q:ℝ)^s / √(q:ℝ) ≤ (q:ℝ)^s/2 := by
    rw [div_le_iff₀ (by linarith : 0 < √(q:ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (q:ℝ)^s)]
  have h2 := (abs_le.mp h).1
  have h3 : 2*(M:ℝ) ≤ (q:ℝ)^s := by exact_mod_cast hM
  exact_mod_cast (show (M:ℝ) ≤ N by linarith)

theorem controlled_graph (hs : 2 ≤ s) (ht : ordinaryWidth s < t) :
    ∀ᶠ q : ℕ in atTop, IsPrimePow q → ∀ M : ℕ, q ≤ M → 2*M ≤ q^s →
      controlled q M s t := by
  classical
  rw [← level_two hs] at ht
  filter_upwards [eventually_ge_atTop 6400, eventually_gt_atTop (2*s),
    fallback_probability.{0} (by decide : 2 ≤ 2) hs] with q hq hqs hf
  intro hp M hm hu
  obtain ⟨K,_,_,hc⟩ := field_of_size hp
  subst q
  by_cases h : 32 ≤ s ∧ extensionRows 2 s ≤ 4*s
  · obtain ⟨U,hN,hi,hG⟩ := main_vertices K (by decide : 2 ≤ 2) h.1 h.2 hqs (by omega) hq
    exact choose_graph _ (fun n hn => hi n (by omega)) (enough_vertices (by omega) hN hu) hm ht
      (hG.trans (small_failure hp.two_le))
  · rw [level, ite_eq_right h] at ht
    let T := 4*2*s^2
    have hT : 16 ≤ T := by unfold T; nlinarith
    have hi := full_strong_degree (S := s) K hT
    have hv : M ≤ (Set.univ : Set (Point K s 0)).ncard := by
      simpa [Point, Nat.card_eq_fintype_card] using (show M ≤ (Fintype.card K)^s by omega)
    exact choose_graph _ hi hv hm ht ((hf K rfl).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
        (small_failure hp.two_le)))

end Thresholds.Off

