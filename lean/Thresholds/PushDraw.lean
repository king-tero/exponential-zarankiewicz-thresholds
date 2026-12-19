import Thresholds.Experiment

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Clean

variable {K A E ι : Type*} [Field K] [AddCommGroup E] [Module K E]

def pushDraw (φ : E →ₗ[K] (A → K)) (U : ι → Submodule K E)
    (ω : ∀ i, ↥(U i)) : Draw (fun i => (U i).map φ) :=
  fun i => ⟨φ (ω i).val, Submodule.apply_coe_mem_map φ (ω i)⟩

private def ontoImage (φ : E →ₗ[K] (A → K)) (H : Submodule K E) : H →ₗ[K] H.map φ :=
  (φ.comp H.subtype).codRestrict _ (Submodule.apply_coe_mem_map φ)

private theorem ontoImage_surjective (φ : E →ₗ[K] (A → K)) (H : Submodule K E) :
    Function.Surjective (ontoImage φ H) := by
  rintro ⟨y, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem independent_push (φ : E →ₗ[K] (A → K)) (H : Submodule K E)
    {s : ℕ} {Y : Set A} (h : Independent (H.map φ) s Y) :
    ∀ n : ℕ, n ≤ s → ∀ t : Fin n → A, Function.Injective t →
      (∀ i, t i ∈ Y) →
      LinearIndependent K (fun i => (LinearMap.proj (t i)).comp (φ.comp H.subtype)) := by
  intro n hn t ht hy
  exact (h n hn t ht hy).map' (ontoImage φ H).dualMap
    (LinearMap.ker_eq_bot.mpr
      (LinearMap.dualMap_injective_of_surjective (ontoImage_surjective φ H)))

private theorem preimage_size {B : Type*} [AddCommGroup B] [Module K B]
    (L : E →ₗ[K] B) (hL : Function.Surjective L) (S : Set B) :
    (L ⁻¹' S).ncard = S.ncard * Nat.card L.ker := by
  obtain ⟨g, hg⟩ := hL.hasRightInverse
  let e : ↥(L ⁻¹' S) ≃ S × L.ker :=
    { toFun := fun x => (⟨L x.val, x.property⟩, ⟨x.val - g (L x.val), by
        rw [LinearMap.mem_ker, map_sub, hg, sub_self]⟩)
      invFun := fun y => ⟨y.2.val + g y.1.val, by
        rw [Set.mem_preimage, map_add, LinearMap.mem_ker.mp y.2.property, hg, zero_add]
        exact y.1.property⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := by
        intro y
        have he : L (y.2.val + g y.1.val) = y.1.val := by
          rw [map_add, LinearMap.mem_ker.mp y.2.property, hg, zero_add]
        exact Prod.ext (Subtype.ext he) (Subtype.ext (by
          change y.2.val + g y.1.val - g (L (y.2.val + g y.1.val)) = y.2.val
          rw [he, add_sub_cancel_right])) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_prod, Nat.card_coe_set_eq]

theorem push_prob [Fintype K] [Fintype ι] (φ : E →ₗ[K] (A → K))
    (U : ι → Submodule K E) [∀ i, FiniteDimensional K (U i)]
    (S : Set (Draw (fun i => (U i).map φ))) :
    prob (pushDraw φ U ⁻¹' S) = prob S := by
  let L := LinearMap.piMap fun i => ontoImage φ (U i)
  have hL : Function.Surjective L := by
    intro y
    choose x hx using fun i => ontoImage_surjective φ (U i) (y i)
    exact ⟨x, funext hx⟩
  let : ∀ i, Finite (U i) := fun _ => Module.finite_of_finite K
  have hk : (Nat.card L.ker : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hd := preimage_size L hL Set.univ
  rw [Set.preimage_univ, Set.ncard_univ, Set.ncard_univ] at hd
  change prob (L ⁻¹' S) = prob S
  rw [prob, prob, preimage_size _ hL, hd, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hk]

end Thresholds.Clean
end
