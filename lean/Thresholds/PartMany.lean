import Thresholds.PartPattern
import Thresholds.PartTensor
import Thresholds.AppPalette

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Partite
open Module Thresholds.Clean

variable {K X Y H I : Type*} [Field K] [Fintype K] [AddCommGroup H] [Module K H]
  [Fintype H] [Fintype X] [Fintype I] {d k : ℕ}

/-- Each injection imposes at most one linear equation per edge on the colouring. -/
theorem many (v : Y → Dual K H) (a : Fin k ↪ Y) (w : I → Fin d → X)
    (C : Set K) (h0 : 0 ∈ C) (hq : C.ncard ^ Fintype.card I ≤ Fintype.card K)
    (B : Set (Ink K H d)) {r : ℝ} (hr : r < 1) (hB : prob B ≤ r) :
    ∃ G : Ink K H d, G ∉ B ∧
      (k.descFactorial (Fintype.card X) : ℝ) *
          ((C.ncard : ℝ)^Fintype.card I * (Fintype.card K : ℝ)^(-(Fintype.card I : ℝ)) - r) ≤
        (occurrences w (fun x => paint v G (a ∘ x) ∈ C) : ℝ) := by
  classical
  let D (f : X ↪ Fin k) := {G : Ink K H d | ∀ i, paint v G (a ∘ f ∘ w i) ∈ C}
  have hD (f : X ↪ Fin k) : (C.ncard : ℝ)^Fintype.card I *
      (Fintype.card K : ℝ)^(-(Fintype.card I : ℝ)) ≤ prob (D f) := by
    let F : Ink K H d →ₗ[K] (I → K) :=
      { toFun := fun G i => paint v G (a ∘ f ∘ w i)
        map_add' := by
          intro G G'
          funext i
          simp only [paint, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := by
          intro c G
          funext i
          simp only [paint, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
    exact App.palette_lower F C h0 hq
  have h := App.many_events D B hr hB hD
  rw [Fintype.card_embedding_eq, Fintype.card_fin] at h
  exact h

end Thresholds.Partite
