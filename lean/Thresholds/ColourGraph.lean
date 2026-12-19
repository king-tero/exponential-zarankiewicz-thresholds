import Thresholds.ColourDefs
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Data.Set.Card.Arithmetic

/-! A dense graph avoiding a complete bipartite subgraph from a colouring of pairs. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Colour

variable {q n S L t : ℕ}

/-- The two injective lists have disjoint ranges whenever all cross edges exist,
since a simple graph has no loops. -/
def free (G : SimpleGraph (Fin n)) (S t : ℕ) : Prop :=
  ∀ (r : Fin S ↪ Fin n) (c : Fin t ↪ Fin n), ¬ ∀ i j, G.Adj (r i) (c j)

theorem free_iff (G : SimpleGraph (Fin n)) (S t : ℕ) :
    free G S t ↔ (completeBipartiteGraph (Fin S) (Fin t)).Free G := by
  constructor
  · rintro hf ⟨f⟩
    refine hf ⟨f ∘ Sum.inl, f.injective.comp Sum.inl_injective⟩
      ⟨f ∘ Sum.inr, f.injective.comp Sum.inr_injective⟩ ?_
    intro i j
    exact f.toHom.map_adj (by simp)
  · intro hf r c h
    apply hf
    refine SimpleGraph.completeBipartiteGraph_isContained_iff.mpr
      ⟨Finset.univ.map r, Finset.univ.map c, by simp, by simp, ?_⟩
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    exact h i j

private def colourClass (χ : Finset (Fin n) → Fin q) (k : Fin q) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ χ {x, y} = k
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem colourClass_free {χ : Finset (Fin n) → Fin q}
    (hχ : fits χ Set.univ 2 S L) (ht : L < t) (k : Fin q) :
    free (colourClass χ k) S t := by
  intro r c hadj
  have hbound := hχ (fun i => {r i}) (Finset.singleton_injective.comp r.injective)
    (fun _ => by simp) (fun _ => Set.subset_univ _) (fun _ => k)
  apply ht.not_ge
  rw [← Nat.card_fin t, ← Set.ncard_range_of_injective c.injective]
  refine (Set.ncard_le_ncard ?_).trans hbound
  rintro _ ⟨j, rfl⟩
  refine ⟨Set.mem_univ _, fun i => ?_, fun i => ?_⟩
  · exact fun heq => (hadj i j).ne' (Finset.mem_singleton.mp heq)
  · exact (hadj i j).symm.2

private theorem large_colourClass (χ : Finset (Fin n) → Fin q) (hq : 0 < q) :
    ∃ k : Fin q, n.choose 2 ≤ q * (colourClass χ k).edgeSet.ncard := by
  let edges := fun k => (colourClass χ k).edgeSet
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image (fun k => (edges k).ncard)
    ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  have hcover : (⊤ : SimpleGraph (Fin n)).edgeSet ⊆ ⋃ k, edges k := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro hxy
      exact Set.mem_iUnion.mpr ⟨χ {x, y}, ⟨(SimpleGraph.top_adj x y).mp hxy, rfl⟩⟩
  refine ⟨k, ?_⟩
  calc
    n.choose 2 = (⊤ : SimpleGraph (Fin n)).edgeSet.ncard := by
      rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_edgeSet,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    _ ≤ (⋃ k, edges k).ncard := Set.ncard_le_ncard hcover
    _ ≤ ∑ k, (edges k).ncard := Set.ncard_iUnion_le_of_fintype edges
    _ ≤ q * (edges k).ncard := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (edges i).ncard)
        (edges k).ncard hk

theorem possible_graph (h : possible (Fin q) 2 S L n) (hq : 0 < q) (ht : L < t) :
    ∃ G : SimpleGraph (Fin n), free G S t ∧ n * (n - 1) ≤ 2 * q * G.edgeSet.ncard := by
  obtain ⟨χ, hχ⟩ := h
  obtain ⟨k, hk⟩ := large_colourClass χ hq
  refine ⟨colourClass χ k, colourClass_free hχ ht k, ?_⟩
  have htwo := Nat.descFactorial_eq_factorial_mul_choose n 2
  rw [Nat.factorial_two, Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm (n - 1)] at htwo
  rw [htwo, mul_assoc]
  exact Nat.mul_le_mul_left 2 hk

theorem possible_extremalNumber (h : possible (Fin q) 2 S L n) (hq : 0 < q) (ht : L < t) :
    n * (n - 1) ≤ 2 * q * SimpleGraph.extremalNumber n
      (completeBipartiteGraph (Fin S) (Fin t)) := by
  classical
  obtain ⟨G, hf, he⟩ := possible_graph h hq ht
  apply he.trans
  apply Nat.mul_le_mul_left
  have hmax := SimpleGraph.card_edgeFinset_le_extremalNumber ((free_iff G S t).mp hf)
  rw [← SimpleGraph.card_edgeSet, Set.fintypeCard_eq_ncard, Fintype.card_fin] at hmax
  exact hmax

end Thresholds.Colour
