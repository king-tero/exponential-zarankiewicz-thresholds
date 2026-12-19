import Thresholds.HardLocal
import Thresholds.HardGlobal
import Thresholds.HardScale
import Thresholds.HardInvert
import Thresholds.HardKST

/-! An independence bound from the edge estimate on every induced subgraph. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Hard

open Filter Real

variable {N s t k : ℕ} {C : ℝ}

/-- Here the volume is twice the number of edges. -/
theorem independence_bound (hs : 2 ≤ s) (hC : 1 ≤ C) (hN : 1 ≤ N)
    (hlog : 32*C*(s:ℝ) ≤ Real.log N) (G : SimpleGraph (Fin N))
    (he : ∀ U : Finset (Fin N),
      volume G U ≤ C * (U.card:ℝ)^((1:ℝ)-1/(s:ℝ)) * U.card) :
    ∃ I : Finset (Fin N), stable G I ∧
      (N:ℝ)^(1/(s:ℝ))*Real.log N ≤ 256*C*s*I.card := by
  let v := (1:ℝ)-1/(s:ℝ)
  let D := 2*C*(N:ℝ)^v
  have hv : 0 ≤ v := sub_nonneg.mpr (div_le_self zero_le_one (by exact_mod_cast
    (show 1 ≤ s by omega)))
  have hC' := zero_lt_one.trans_le hC
  have hn : 0 < (N:ℝ) := by positivity
  obtain ⟨a,b,ha,hu,hb,hD,hd,hac,hl⟩ := parameters hs hC hN hlog
  have hvol : 2 * volume G Finset.univ ≤ D * (Finset.univ : Finset (Fin N)).card := by
    refine (mul_le_mul_of_nonneg_left (he _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    unfold D v
    exact le_of_eq (by ring)
  obtain ⟨Y,_,hy,hdeg⟩ := trim G _ hD hvol
  have hlcl (x : Fin N) (hx : x ∈ Y) (U : Finset (Fin N)) (hU : U ⊆ neigh G Y x) :
      2*a*volume G U ≤ U.card := by
    have hc : (U.card:ℝ) ≤ D := le_trans (by exact_mod_cast Finset.card_le_card hU) (hdeg x hx)
    calc
      _ ≤ 2*a*(C * (U.card:ℝ)^v * U.card) :=
        mul_le_mul_of_nonneg_left (he U) (by positivity)
      _ = 2*a*C*(U.card:ℝ)^v * U.card := by ring
      _ ≤ 2*a*C*D^v * U.card := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (rpow_le_rpow (by positivity) hc hv) (by positivity)) (by positivity)
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hac
  obtain ⟨I,hI,hm⟩ := global_bound G Y ha hb hD hdeg
    (fun x hx => local_bound G hx ha hu hb hD hd (hlcl x hx))
  refine ⟨I, ((mem_family G).mp hI).2, ?_⟩
  rw [Finset.card_univ, Fintype.card_fin] at hy
  have hy' : (N:ℝ) ≤ 2 * Y.card := by exact_mod_cast hy
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^v by positivity)
  calc
    _ = (N:ℝ) * Real.log N := by
      rw [← mul_assoc, ← rpow_add hn, show v + 1/(s:ℝ) = 1 by unfold v; ring, rpow_one]
    _ ≤ (2 * (Y.card:ℝ)) * (4*s*b) := mul_le_mul hy' hl
      (log_nonneg (by exact_mod_cast hN)) (by positivity)
    _ = 8*s*(b*Y.card) := by ring
    _ ≤ 8*s*(16*D*I.card) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by unfold D; ring


/-- Every avoiding colouring has at most this many vertices. -/
theorem upper (hs : 2 ≤ s) (k t : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, Off.witness k n s t N →
      (N:ℝ) ≤ B * ((n:ℝ) / Real.log n)^s := by
  obtain ⟨C,hC,hvol⟩ := union_sparse hs k t
  let A := 256*C*s
  have hA : 1 ≤ A := by
    have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
    unfold A
    nlinarith
  have hlarge : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 32*C*(s : ℝ) ≤ log (N : ℝ) :=
    (eventually_ge_atTop 1).and
      ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _))
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp hlarge
  refine ⟨A^s,one_le_pow₀ hA,?_⟩
  filter_upwards [invert hs hA N₀] with n hi N hw
  apply hi N
  intro hn
  obtain ⟨G,hG,h⟩ := witness_small hw
  obtain ⟨I,hI,hbound⟩ := independence_bound hs hC (hN N hn).1 (hN N hn).2 _ (hvol G hG)
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (h I hI).le) (zero_le_one.trans hA))

end Thresholds.Hard

