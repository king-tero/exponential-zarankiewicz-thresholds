import Thresholds.Applications
import Thresholds.ColourGraph
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finite.Perm

/-! Clique counts and complete bipartite graph avoidance in the graph case. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App

variable {m n s t : ℕ}

def pairs (m : ℕ) : Finset (Finset (Fin m)) := Finset.univ.powersetCard 2

theorem pairs_card (m : ℕ) : (pairs m).card = m.choose 2 := by
  simp [pairs, Finset.card_powersetCard]

theorem pairs_uniform (m : ℕ) : ∀ e ∈ pairs m, e.card = 2 :=
  fun _ he => (Finset.mem_powersetCard.mp he).2

def graph (H : Host n) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ H {x, y}
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem graph_free {H : Host n} (h : avoids H 2 s t) :
    (completeBipartiteGraph (Fin s) (Fin t)).Free (graph H) := by
  apply (Colour.free_iff _ _ _).mp
  intro r c hadj
  have hbound := h (fun i => {r i}) (Finset.singleton_injective.comp r.injective)
    (fun _ => by simp)
  apply hbound.not_ge
  rw [← Nat.card_fin t, ← Set.ncard_range_of_injective c.injective]
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨fun i he => (hadj i j).ne' (Finset.mem_singleton.mp he), fun i => (hadj i j).symm.2⟩

private theorem image_clique_iff (H : Host n) (f : Fin m ↪ Fin n) :
    (∀ e ∈ pairs m, H (e.map f)) ↔ Finset.univ.map f ∈ (graph H).cliqueSet m := by
  rw [SimpleGraph.mem_cliqueSet_iff, SimpleGraph.isNClique_iff, Finset.card_map,
    Finset.card_univ, Fintype.card_fin, and_iff_left rfl]
  constructor
  · intro h x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    refine ⟨hxy, ?_⟩
    have hij : i ≠ j := fun heq => hxy (congrArg f heq)
    have hp : ({i, j} : Finset (Fin m)) ∈ pairs m :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩
    simpa only [Finset.map_insert, Finset.map_singleton] using h _ hp
  · intro h e he
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (pairs_uniform m e he)
    have hmem (a : Fin m) : f a ∈ Finset.univ.map f :=
      Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩
    rw [Finset.map_insert, Finset.map_singleton]
    exact (h (hmem i) (hmem j) (f.injective.ne hij)).2

/-- Every ordering of a fixed image of size m occurs once. -/
private theorem image_fibre_card (T : Finset (Finset (Fin n))) {A : Finset (Fin n)}
    (hA : A ∈ T) (hm : A.card = m) :
    ((Finset.univ.filter fun f : Fin m ↪ Fin n => Finset.univ.map f ∈ T).filter
      (fun f => Finset.univ.map f = A)).card = m.factorial := by
  have hcard : (Finset.univ : Finset (Fin m ↪ A)).card = m.factorial := by
    rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
      hm, Nat.descFactorial_self]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun f _ => f.trans (.subtype (· ∈ A))) ?_ ?_ ?_
  · intro f _
    have him : Finset.univ.map (f.trans (.subtype (· ∈ A))) = A := by
      refine Finset.eq_of_subset_of_card_le ?_ (by simp [hm])
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact (f i).property
    simp [him, hA]
  · intro f _ g _ heq
    exact Function.Embedding.ext fun i => Subtype.ext (congrArg (fun k => k i) heq)
  · intro g hg
    have hmem (i : Fin m) : g i ∈ A := by
      rw [← (Finset.mem_filter.mp hg).2]
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    exact ⟨g.codRestrict A hmem, Finset.mem_univ _, rfl⟩

theorem clique_injections (H : Host n) (m : ℕ) :
    injections (pairs m) H = m.factorial * ((graph H).cliqueSet m).ncard := by
  classical
  let T := ((graph H).cliqueSet m).toFinset
  let V := Finset.univ.filter (fun f : Fin m ↪ Fin n => Finset.univ.map f ∈ T)
  have hV : injections (pairs m) H = V.card := by
    unfold injections
    rw [← Set.ncard_coe_finset V]
    congr 1
    ext f
    simp only [V, T, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_toFinset, image_clique_iff]
  have hT : ((graph H).cliqueSet m).ncard = T.card := by
    rw [← Set.fintypeCard_eq_ncard, ← Set.toFinset_card]
  have hmap : Set.MapsTo (fun f : Fin m ↪ Fin n => Finset.univ.map f) V T :=
    fun _ hf => (Finset.mem_filter.mp hf).2
  rw [hV, hT, Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ = ∑ _A ∈ T, m.factorial := by
      refine Finset.sum_congr rfl fun A hA => image_fibre_card T hA ?_
      exact (SimpleGraph.mem_cliqueSet_iff.mp (Set.mem_toFinset.mp hA)).card_eq
    _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]

theorem pairs_automorphisms (m : ℕ) : automorphisms (pairs m) = m.factorial := by
  have h : {f : Equiv.Perm (Fin m) | ∀ e ∈ pairs m, e.map f.toEmbedding ∈ pairs m} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro f e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_map, pairs_uniform m e he]⟩
  rw [automorphisms, h, Set.ncard_univ, Nat.card_perm, Nat.card_fin]

theorem graph_cliques (H : Host n) (m : ℕ) :
    copies (pairs m) H = ((graph H).cliqueSet m).ncard := by
  rw [copies, clique_injections, pairs_automorphisms, Nat.mul_div_cancel_left _ (Nat.factorial_pos m)]

end Thresholds.App
