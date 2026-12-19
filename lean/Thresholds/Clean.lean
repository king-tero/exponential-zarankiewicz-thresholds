import Thresholds.FormalDraw
import Thresholds.VertexPoly

/-! Lemma 10 for the formal polynomials of the article. The estimate is uniform
and applies to the shorter-list construction of Section 7 as well. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Clean

open Real Filter

variable {K : Type*} [Field K] [Fintype K] {w L B d S J : ℕ}

/-- S independent main equations followed by the terminal equations in decreasing
order of their indices, from δ_w to δ_1. -/
def afterFirst (K : Type*) [Field K] (B S T : ℕ) (e : Fin w → Fin L) :
    Fin (S + w) → Submodule K (Poly K L B) :=
  Fin.append (fun _ : Fin S => polyH K B e)
    (fun i : Fin w => polyT K L B (terminalDegree T (w - i.val)))

instance afterFirst_finite (K : Type*) [Field K] (B S T : ℕ) (e : Fin w → Fin L)
    (i : Fin (S + w)) : FiniteDimensional K (afterFirst K B S T e i) := by
  unfold afterFirst
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    infer_instance
  · rw [Fin.append_right]
    infer_instance

theorem afterFirst_le (K : Type*) [Field K] (B S T : ℕ) (e : Fin w → Fin L)
    (i : Fin (S + w)) : polyH K B e ≤ afterFirst K B S T e i := by
  unfold afterFirst
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right]
    exact poly_le K B e (terminalDegree_spec T (by omega : 1 ≤ w - j.val)).1

def yCount (S J : ℕ) : ℕ := 2 * S + lowerCuts J - cubicRows J

theorem yCount_sum (hJ : J ≤ S) (w : ℕ) :
    cubicRows J + w + yCount S J = S + lowerCuts J + (S + w) := by
  have hr : cubicRows J ≤ J := by
    apply Nat.ceil_le.mpr
    linarith [Nat.cast_nonneg (α := ℝ) J]
  unfold yCount
  omega

/-- A draw contains P equations in C, S in H and w of the respective total degrees.
The good event asks for simultaneous vanishing on a retained set, its size bound
and linear independence as functionals on the original polynomial space H. -/
def good (K : Type*) [Field K] [Fintype K] (d S J : ℕ) :=
  let w := extensionRows d S
  let L := cubicRows J + w
  let B := yCount S J
  let e : Fin w → Fin L := Fin.natAdd (cubicRows J)
  let G := afterFirst K B S (mainTarget d S) e
  retained (polyEval K L B).toLinearMap (polyH K B e) J
    ((Fintype.card K : ℝ)^S) (√(Fintype.card K))
    (family (lowerCuts J) (polyC K L B) G)


theorem clean_short (K : Type*) [Field K] [Fintype K] (hd : 2 ≤ d)
    (hS : 32 ≤ S) (hJ : J ≤ S)
    (hq : 2 * S < Fintype.card K) :
    prob ((good K d S J)ᶜ) ≤ 36 / √(Fintype.card K) := by
  let B := yCount S J
  let w := extensionRows d S
  let e : Fin w → Fin (cubicRows J + w) := Fin.natAdd (cubicRows J)
  exact formal_draw _ (poly_spaces K B e) (afterFirst_le K B S (mainTarget d S) e)
    rfl rfl rfl (yCount_sum hJ w) hS hJ (extension_lower hd (by omega)) hq

/-- Lemma 10 with explicit relative size error 2/√q and failure probability 36/√q. -/
theorem clean (K : Type*) [Field K] [Fintype K] (hd : 2 ≤ d)
    (hS : 32 ≤ S) (hq : 2 * S < Fintype.card K) :
    prob ((good K d S S)ᶜ) ≤ 36 / √(Fintype.card K) :=
  clean_short K hd hS le_rfl hq

theorem complement_prob {Ω : Type*} [Finite Ω] [Nonempty Ω] (E : Set Ω) :
    prob E + prob Eᶜ = 1 := by
  have ht : (Nat.card Ω : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [prob, prob, ← add_div, ← Nat.cast_add, Set.ncard_add_ncard_compl, div_self ht]

private theorem retained_complement {K E A : Type*} [Field K] [Fintype K]
    [AddCommGroup E] [Module K E] {P D : ℕ} (φ : E →ₗ[K] (A → K))
    (H C : Submodule K E) (s : ℕ) (M r : ℝ) (G : Fin D → Submodule K E)
    [FiniteDimensional K C] [∀ i, FiniteDimensional K (G i)] :
    let W := retained φ H s M r (family P C G)
    prob W + prob Wᶜ = 1 := by
  let : ∀ i, Finite (family P C G i) := by
    rintro (i|i)
    · exact (Module.finite_of_finite K : Finite C)
    · exact (Module.finite_of_finite K : Finite (G i))
  exact complement_prob _

theorem clean_success (K : Type*) [Field K] [Fintype K] (hd : 2 ≤ d)
    (hS : 32 ≤ S) (hJ : J ≤ S) (hq : 2 * S < Fintype.card K) :
    1 - 36 / √(Fintype.card K) ≤ prob (good K d S J) ∧ prob (good K d S J) ≤ 1 := by
  have ht : prob (good K d S J) + prob ((good K d S J)ᶜ) = 1 := by
    unfold good
    dsimp only
    exact retained_complement _ _ _ _ _ _ _
  have h := clean_short K hd hS hJ hq
  have hn : 0 ≤ prob ((good K d S J)ᶜ) := by unfold prob; positivity
  constructor <;> linarith

theorem clean_decay (c : ℝ) :
    Tendsto (fun q : ℕ => c / √(q : ℝ)) atTop (nhds 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop c

end Thresholds.Clean
end

