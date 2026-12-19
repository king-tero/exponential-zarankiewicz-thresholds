import Thresholds.OffDefs
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! Three relabelled copies suffice. If all pairs of permutations have a
common independent tuple with the original graph, its `m!` reorderings
give the reverse of the required strict counting inequality. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Off
open Equiv

variable {I X : Type*} [Fintype I]

private def move (u v : I ↪ X) : Perm X :=
  Classical.choose (Perm.exists_extending_pair u v u.injective v.injective)

/-- Change a permutation so that it takes the ordered tuple `u` to `v`.
The change only uses the old and new images of `u`. -/
private def retarget (p : Perm X) (u v : I ↪ X) : Perm X :=
  p.trans (move (u.trans p.toEmbedding) v)

private theorem retarget_apply (p : Perm X) (u v : I ↪ X) (i : I) :
    retarget p u v (u i) = v i :=
  Classical.choose_spec (Perm.exists_extending_pair (u.trans p.toEmbedding) v
    (u.trans p.toEmbedding).injective v.injective) i

private theorem retarget_inj {p q : Perm X} {u v w : I ↪ X}
    (he : u.trans p.toEmbedding = u.trans q.toEmbedding)
    (hr : retarget p u v = retarget q u w) : p = q ∧ v = w := by
  have hvw : v = w := by
    apply Function.Embedding.ext
    intro i
    rw [← retarget_apply p u v i, ← retarget_apply q u w i, hr]
  subst w
  refine ⟨Equiv.ext (fun x => ?_), rfl⟩
  unfold retarget at hr
  rw [he] at hr
  exact (move (u.trans q.toEmbedding) v).injective (Equiv.congr_fun hr x)

/-- If every pair of shuffles has at least `|B|` common ordered tuples, then
`|B|` times the square of the number of all tuples is at most the cube of `|A|`. -/
private theorem common_count {B : Type*} [Fintype X] (A : Set (I ↪ X))
    (F : Perm X × Perm X → B → (I ↪ X)) (hf : ∀ p, Function.Injective (F p))
    (hA : ∀ p b, F p b ∈ A ∧ (F p b).trans p.1.toEmbedding ∈ A ∧
      (F p b).trans p.2.toEmbedding ∈ A) :
    Nat.card B * Nat.card (I ↪ X)^2 ≤ A.ncard^3 := by
  let encode : ((Perm X × Perm X) × B × (I ↪ X) × (I ↪ X)) →
      ((Perm X × Perm X) × A × A × A) := fun z =>
    let p := z.1
    let b := z.2.1
    let u := F p b
    ((retarget p.1 u z.2.2.1, retarget p.2 u z.2.2.2), ⟨u, (hA p b).1⟩,
      ⟨_, (hA p b).2.1⟩, ⟨_, (hA p b).2.2⟩)
  have hi : Function.Injective encode := by
    rintro ⟨⟨p, q⟩, b, x, y⟩ ⟨⟨p', q'⟩, b', x', y'⟩ he
    simp only [encode, Prod.mk.injEq, Subtype.mk.injEq] at he
    obtain ⟨⟨hp, hq⟩, hu, hx, hy⟩ := he
    rw [← hu] at hp hq hx hy
    obtain ⟨rfl, rfl⟩ := retarget_inj hx hp
    obtain ⟨rfl, rfl⟩ := retarget_inj hy hq
    rw [hf _ hu]
  have hc := Nat.card_le_card_of_injective encode hi
  simp only [Nat.card_prod, Nat.card_coe_set_eq] at hc
  rw [pow_two, show A.ncard^3 = A.ncard * (A.ncard * A.ncard) by ring]
  exact Nat.le_of_mul_le_mul_left hc (Nat.mul_pos Nat.card_pos Nat.card_pos)

private theorem common_shuffles {M m : ℕ} {G : SimpleGraph (Fin M)}
    (h : countIndependent G m ^ 3 < m.factorial * (M.descFactorial m)^2) :
    ∃ p : Perm (Fin M) × Perm (Fin M), ∀ f : Fin m ↪ Fin M,
      ¬ (independent G f ∧ independent G (f.trans p.1.toEmbedding) ∧
        independent G (f.trans p.2.toEmbedding)) := by
  classical
  by_contra! bad
  choose f hf using bad
  let F := fun p (b : Perm (Fin m)) => b.toEmbedding.trans (f p)
  have hi (p) : Function.Injective (F p) := by
    intro b b' hb
    apply Equiv.ext
    intro i
    exact (f p).injective (congrArg (fun u : Fin m ↪ Fin M => u i) hb)
  have hc := common_count {u : Fin m ↪ Fin M | independent G u} F hi (by
    intro p b
    exact ⟨fun i j => (hf p).1 (b i) (b j), fun i j => (hf p).2.1 (b i) (b j),
      fun i j => (hf p).2.2 (b i) (b j)⟩)
  rw [Nat.card_perm, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin] at hc
  exact h.not_ge hc

theorem shuffle {M m s t k : ℕ} (hk : 3 ≤ k) {G : SimpleGraph (Fin M)}
    (hg : (completeBipartiteGraph (Fin s) (Fin t)).Free G)
    (h : countIndependent G m ^ 3 < m.factorial * (M.descFactorial m)^2) :
    witness k m s t M := by
  obtain ⟨p, hp⟩ := common_shuffles h
  let σ := fun i : Fin k => if i.val = 0 then Equiv.refl (Fin M)
    else if i.val = 1 then p.1 else p.2
  refine ⟨fun i => G.comap (σ i), fun i =>
    SimpleGraph.Free.congr_right (SimpleGraph.Iso.comap (σ i) G) hg, ?_⟩
  intro f hf
  exact hp f ⟨hf ⟨0, by omega⟩, hf ⟨1, by omega⟩, hf ⟨2, by omega⟩⟩

end Thresholds.Off
end
