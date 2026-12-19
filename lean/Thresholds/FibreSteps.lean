import Thresholds.Systems
import Thresholds.LeadCoords
import Thresholds.AuxChance

/-! Terminal projections before and during the main cuts. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo
open MvPolynomial Thresholds.Clean

variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L]
  {B R P N w k v : ℕ} {c : Fin P → Aux K B R w} {x : Fin N → MainEq K B R w}

/-- The initial leading cone controls the dimension, up to the w terminal variables. -/
theorem initial_dim (hc : goodCone L N c) :
    ∀ p ∈ (initial L c).minimalPrimes, dim p ≤ N+w := by
  intro p hp
  let a := fun i => map (algebraMap K L) (c i).val
  have ha : leadIdeal R w B (fun _ : Fin P => 5) a = cone L c := by
    simp only [leadIdeal, a, cone, auxForm, lead_map]
  have hi := fibre_projection (R := R) (w := w) (k := N) (fun _ => 5) a
    (fun _ => by decide) (fun i => fits_map _ (lead_C (c i).property))
    (by rw [ha]; exact hc) hp.1.1 (fun _ : Fin 0 => 0)
    (fun i => Or.inl (hp.1.2 (Ideal.subset_span ⟨i, rfl⟩)))
  obtain ⟨b, hb⟩ := hi
  have he : Function.Injective b := fun i j hij => hb.injective (by rw [hij])
  have h := Fintype.card_le_of_injective b he
  simp only [Fintype.card_fin] at h
  omega

/-- At each prefix of the main equations, the unexposed equations account for
at most one lost independent coordinate apiece. -/
theorem prefix_indep (hN : P+N = B+R) (hk : 0 < k) (hw : w = k+v)
    (hs : smallCone L k c x) (i : Fin N) :
    ∀ p ∈ (stage (initial L c) (mainPoly L) (n := i.val)
      (fun j => x (Fin.castLE i.isLt.le j))).minimalPrimes,
      indepOn p (terminal R w B) (v+1) := by
  intro p hp
  let a := fun j => map (algebraMap K L) (c j).val
  let m := fun j => map (algebraMap K L) (x j).val
  let pre := fun j : Fin i.val => m (Fin.castLE i.isLt.le j)
  have hp' : p ∈ (Ideal.span (Set.range (Sum.elim a pre))).minimalPrimes := by
    rw [Set.Sum.elim_range, Ideal.span_union]
    exact hp
  have hdim := dimension_of_cuts (Sum.elim a pre) hp'
  simp only [Fintype.card_sum, Fintype.card_fin] at hdim
  let d := Sum.elim (fun _ : Fin P => 5) (fun _ : Fin N => 6)
  have hlead : leadIdeal R w B d (Sum.elim a m) = stage (cone L c) (mainForm L) x := by
    unfold d
    rw [leadIdeal_sum]
    simp only [leadIdeal, a, m, stage, cone, auxForm, mainForm, lead_map]
  have hf : ∀ j, fits R w B (d j) (Sum.elim a m j) := by
    rintro (j | j)
    · exact fits_map _ (lead_C (c j).property)
    · exact fits_map _ (lead_H (x j).property)
  let post (j : Fin (N-i.val)) := m ⟨i.val + j.val, by omega⟩
  have hrest : ∀ j, Sum.elim a m j ∈ p ∨ Sum.elim a m j ∈ Set.range post := by
    rintro (j | j)
    · exact Or.inl (hp'.1.2 (Ideal.subset_span ⟨.inl j, rfl⟩))
    by_cases hj : j.val < i.val
    · exact Or.inl (hp'.1.2 (Ideal.subset_span ⟨.inr ⟨j.val, hj⟩, rfl⟩))
    · right
      refine ⟨⟨j.val-i.val, by omega⟩, ?_⟩
      exact congrArg m (Fin.ext (Nat.add_sub_of_le (le_of_not_gt hj)))
  have hi := fibre_projection (R := R) (w := w) (k := k-1) d (Sum.elim a m)
    (by rintro (j | j) <;> simp [d]) hf
    (by rw [hlead]; exact fun q hq => Nat.le_sub_one_of_lt (hs q hq)) hp.1.1 post hrest
  refine indepOn_shrink ?_ hi
  rw [Fintype.card_fin]
  omega

end Thresholds.Geo
