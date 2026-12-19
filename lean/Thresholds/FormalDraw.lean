import Thresholds.VertexSet
import Thresholds.PushDraw

/-! Transfer the uniform estimate to a draw of formal equations, without assuming
that polynomial evaluation on the finite ambient space is injective. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Clean

open Module Real

variable {K A E ι : Type*} [Field K] [AddCommGroup E] [Module K E]
variable {P L B D S J w : ℕ}

def retained (φ : E →ₗ[K] (A → K)) (H : Submodule K E) (s : ℕ) (M r : ℝ)
    (U : ι → Submodule K E) : Set (∀ i, ↥(U i)) :=
  {ω | ∃ Y : Set A, (∀ x ∈ Y, ∀ i, φ (ω i).val x = 0) ∧
    |(Y.ncard : ℝ) - M| ≤ 2 * M / r ∧
    ∀ n : ℕ, n ≤ s → ∀ t : Fin n → A, Function.Injective t → (∀ i, t i ∈ Y) →
      LinearIndependent K (fun i => (LinearMap.proj (t i)).comp (φ.comp H.subtype))}

variable [Fintype K]

theorem retained_failure [Fintype ι]
    (φ : E →ₗ[K] (A → K)) (H : Submodule K E) (s : ℕ) (M r : ℝ)
    (U : ι → Submodule K E) [∀ i, FiniteDimensional K (U i)] :
    prob ((retained φ H s M r U)ᶜ) ≤
      prob ((cleanEvent (H.map φ) s M r (locus (fun i => (U i).map φ)))ᶜ) := by
  let : ∀ i, Finite (U i) := fun _ => Module.finite_of_finite K
  rw [← push_prob φ U]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro ω hbad
  change ¬ _ at hbad ⊢
  rintro ⟨Y,hsub,hs,hind⟩
  exact hbad ⟨Y,fun x hx => hsub hx,hs,independent_push φ H hind⟩

def family (P : ℕ) (C : Submodule K E) (G : Fin D → Submodule K E) :
    Fin P ⊕ Fin D → Submodule K E := Sum.elim (fun _ => C) G

theorem formal_draw
    (φ : E →ₗ[K] (Point K L B → K)) {H C : Submodule K E} {G : Fin D → Submodule K E}
    [FiniteDimensional K C] [∀ i, FiniteDimensional K (G i)]
    (h : Spaces (H.map φ) (C.map φ)) (hG : ∀ i, H ≤ G i)
    (hP : P = lowerCuts J) (hD : D = S + w) (hL : L = cubicRows J + w)
    (hB : L + B = S + P + D) (hS : 32 ≤ S) (hJ : J ≤ S)
    (hw : 21 * Real.sqrt S ≤ w) (hq : 2 * S < Fintype.card K) :
    prob ((retained φ H J ((Fintype.card K : ℝ)^S) (√(Fintype.card K)) (family P C G))ᶜ)
      ≤ 36 / √(Fintype.card K) := by
  let : ∀ i, FiniteDimensional K (family P C G i) := by
    rintro (i|i)
    · exact (inferInstance : FiniteDimensional K C)
    · exact (inferInstance : FiniteDimensional K (G i))
  apply (retained_failure _ _ _ _ _ _).trans
  have hf : (fun i => (family P C G i).map φ) =
      spaces P (C.map φ) (fun i => (G i).map φ) := by
    funext i
    cases i <;> rfl
  rw [hf]
  exact independent_vertices h (G := fun i => (G i).map φ)
    (fun i => Submodule.map_mono (hG i)) hP hD hL hB hS hJ hw hq

end Thresholds.Clean
end

