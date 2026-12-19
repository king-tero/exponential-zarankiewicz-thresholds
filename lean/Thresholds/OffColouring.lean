import Thresholds.OffDefs

/-! Translating a family of graphs into disjoint colour classes. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Off

def avoiding (k n s t M : ℕ) : Prop :=
  ∃ χ : Finset (Fin M) → Option (Fin k),
    (∀ i : Fin k, (completeBipartiteGraph (Fin s) (Fin t)).Free
      (App.graph (fun e => χ e = some i))) ∧
    ∀ f : Fin n ↪ Fin M, ¬ ∀ i j, i ≠ j → χ {f i, f j} = none

/-- An edge in several graphs receives one of their colours. Exactly the
uncovered pairs receive the extra colour. -/
theorem witness_iff {k n s t M : ℕ} : witness k n s t M ↔ avoiding k n s t M := by
  classical
  constructor
  · rintro ⟨G, hG, h⟩
    let χ (e : Finset (Fin M)) : Option (Fin k) :=
      if hc : ∃ c, (G c).IsNClique 2 e then some hc.choose else none
    refine ⟨χ, ?_, ?_⟩
    · intro i
      have hle : App.graph (fun e => χ e = some i) ≤ G i := by
        rintro x y ⟨hne, hc⟩
        have hi : (G i).IsNClique 2 {x, y} := by
          unfold χ at hc
          split at hc
          · rename_i hex
            exact Option.some.inj hc ▸ hex.choose_spec
          · contradiction
        exact hi.1 (by simp) (by simp) hne
      exact fun hcopy => hG i (hcopy.trans (SimpleGraph.IsContained.of_le hle))
    · intro f hf
      apply h f
      intro i u v hadj
      have hp : ∃ c, (G c).IsNClique 2 {f u, f v} := by
        refine ⟨i, ⟨?_, Finset.card_pair hadj.ne⟩⟩
        rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]
        exact fun _ => hadj
      have hn := hf u v (fun he => hadj.ne (congrArg f he))
      unfold χ at hn
      rw [dite_eq_left hp] at hn
      contradiction
  · rintro ⟨χ, hχ, h⟩
    refine ⟨fun i => App.graph (fun e => χ e = some i), hχ, ?_⟩
    intro f hf
    apply h f
    intro i j hij
    by_contra hne
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
    exact hf c i j ⟨f.injective.ne hij, hc⟩

theorem restrict {k n s t M N : ℕ} (h : witness k n s t M) (hN : N ≤ M) :
    witness k n s t N := by
  obtain ⟨G, hG, h⟩ := h
  let e := Fin.castLEEmb hN
  refine ⟨fun i => (G i).comap e, ?_, fun f hf => h (f.trans e) hf⟩
  exact fun i hc => hG i (hc.trans (SimpleGraph.Embedding.comap e (G i)).isContained)

end Thresholds.Off
