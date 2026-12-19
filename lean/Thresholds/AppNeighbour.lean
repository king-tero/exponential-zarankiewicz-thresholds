import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Set.Card.Arithmetic

/-! Reduction of clique counts to induced neighbourhoods. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App

variable {X : Type*} {G : SimpleGraph X} {s t : ℕ}

/-- Add the centre of the neighbourhood to the first side of a bipartite copy. -/
theorem neighbourhood_free (h : (completeBipartiteGraph (Fin (s+1)) (Fin t)).Free G) (x : X) :
    (completeBipartiteGraph (Fin s) (Fin t)).Free (G.induce (G.neighborSet x)) := by
  classical
  intro hcopy
  obtain ⟨a, b, ha, hb, hcross⟩ := SimpleGraph.completeBipartiteGraph_isContained_iff.mp hcopy
  let e : G.neighborSet x ↪ X := Function.Embedding.subtype _
  apply h
  refine SimpleGraph.completeBipartiteGraph_isContained_iff.mpr
    ⟨insert x (a.map e), b.map e, ?_, ?_, ?_⟩
  · have hx : x ∉ a.map e := a.notMem_map_subtype_of_not_property G.notMem_neighborSet_self
    rw [Finset.card_insert_of_notMem hx, Finset.card_map, ha, Fintype.card_fin, Fintype.card_fin]
  · rw [Finset.card_map, hb]
  · intro y hy z hz
    obtain ⟨z, hzb, rfl⟩ := Finset.mem_map.mp hz
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact z.property
    · obtain ⟨y, hya, rfl⟩ := Finset.mem_map.mp hy
      exact hcross hya hzb

/-- Every nonempty clique is obtained by adjoining a vertex to a clique in its neighbourhood. -/
theorem clique_neighbours [Fintype X] (G : SimpleGraph X) (m : ℕ) :
    (G.cliqueSet (m+1)).ncard ≤
      ∑ x : X, ((G.induce (G.neighborSet x)).cliqueSet m).ncard := by
  classical
  let extend (x : X) (a : Finset (G.neighborSet x)) :=
    insert x (a.map (Function.Embedding.subtype _))
  let T (x : X) := extend x '' (G.induce (G.neighborSet x)).cliqueSet m
  have hcover : G.cliqueSet (m+1) ⊆ ⋃ x, T x := by
    intro a ha
    have hc := SimpleGraph.mem_cliqueSet_iff.mp ha
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hc.card_eq]; exact Nat.succ_pos _)
    have hn : ∀ y ∈ a.erase x, y ∈ G.neighborSet x := by
      intro y hy
      obtain ⟨hne, hya⟩ := Finset.mem_erase.mp hy
      exact hc.isClique hx hya hne.symm
    refine Set.mem_iUnion.mpr ⟨x, (a.erase x).subtype (· ∈ G.neighborSet x), ?_, ?_⟩
    · rw [SimpleGraph.mem_cliqueSet_iff, SimpleGraph.isNClique_induce_iff,
        Finset.subtype_map_of_mem hn]
      exact hc.erase_of_mem hx
    · exact congrArg (insert x) (Finset.subtype_map_of_mem hn) |>.trans (Finset.insert_erase hx)
  exact (Set.ncard_le_ncard hcover).trans <|
    (Set.ncard_iUnion_le_of_fintype T).trans <|
      Finset.sum_le_sum fun _ _ => Set.ncard_image_le

theorem clique_two (G : SimpleGraph X) : (G.cliqueSet 2).ncard = G.edgeSet.ncard := by
  classical
  have himage : G.cliqueSet 2 = Sym2.toFinset '' G.edgeSet := by
    apply Set.Subset.antisymm
    · intro a ha
      have hc := SimpleGraph.mem_cliqueSet_iff.mp ha
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc.card_eq
      refine ⟨Sym2.mk x y, ?_, Sym2.toFinset_mk_eq⟩
      exact hc.isClique (by simp) (by simp) hxy
    · rintro _ ⟨e, he, rfl⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hxy := G.mem_edgeSet.mp he
        rw [Sym2.toFinset_mk_eq, SimpleGraph.mem_cliqueSet_iff, SimpleGraph.isNClique_iff,
          Finset.coe_pair, SimpleGraph.isClique_pair]
        exact ⟨fun _ => hxy, Finset.card_pair hxy.ne⟩
  rw [himage]
  apply Set.ncard_image_of_injective
  intro a b hab
  exact Sym2.ext fun x => by rw [← Sym2.mem_toFinset, hab, Sym2.mem_toFinset]

end Thresholds.App
