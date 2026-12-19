import Thresholds.AppPrune
import Thresholds.AppCopies
import Thresholds.PartGrouping
import Thresholds.PartPattern

/-! Selecting a palette to retain labelled copies of a prescribed pattern. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds

private theorem prune_embeddings {X E : Type*} [Finite X] {F : Finset E} {q h n : ℕ}
    (paint : (X ↪ Fin n) → F → Fin q) (he : F.card ≤ h) (hh : h ≤ q) :
    ∃ C : Set (Fin q), C.ncard = h ∧ n.descFactorial (Nat.card X) * h.descFactorial F.card ≤
      {f : X ↪ Fin n | ∀ i, paint f i ∈ C}.ncard * q.descFactorial F.card := by
  classical
  let _ := Fintype.ofFinite X
  have hs (f : X ↪ Fin n) : (Set.range (paint f)).ncard ≤ F.card := by
    rw [← Set.image_univ]
    refine (Set.ncard_image_le (Set.toFinite _)).trans_eq ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
  simpa only [Set.range_subset_iff, Fintype.card_embedding_eq, Fintype.card_fin,
    Nat.card_eq_fintype_card] using
    App.prune (fun f => Set.range (paint f)) hs he (by simpa using hh)

namespace App

theorem prune_ordinary {d S L q h n v t : ℕ} (hp : Colour.possible (Fin q) d S L n)
    (F : Finset (Finset (Fin v))) (he : F.card ≤ h) (hh : h ≤ q) (ht : h^S * L < t) :
    ∃ H : Host n, avoids H d S t ∧
      n.descFactorial v * h.descFactorial F.card ≤ injections F H * q.descFactorial F.card := by
  obtain ⟨χ, hχ⟩ := hp
  obtain ⟨C, hc, hC⟩ :=
    prune_embeddings (fun (f : Fin v ↪ Fin n) (e : F) => χ (e.val.map f)) he hh
  refine ⟨_, avoid_group hχ C (by rwa [hc]), ?_⟩
  simpa only [Nat.card_fin, Subtype.forall, injections] using hC

end App

namespace Partite

theorem prune_parts {X : Type*} [Finite X] {d S J L k h t q : ℕ} {F : Finset (Finset X)}
    (hp : possible (Fin q) d S J L k) (w : F → Fin d → X)
    (he : F.card ≤ h) (hh : h ≤ q) (ht : h^S * L < t) :
    ∃ R : (Fin d → Fin k) → Prop, avoids R S J t ∧
      k.descFactorial (Nat.card X) * h.descFactorial F.card ≤
        occurrences w R * q.descFactorial F.card := by
  obtain ⟨χ, hχ⟩ := hp
  obtain ⟨C, hc, hC⟩ := prune_embeddings (fun (f : X ↪ Fin k) i => χ (f ∘ w i)) he hh
  exact ⟨_, avoid_group hχ C (by rwa [hc]), hC⟩

end Partite
end Thresholds
