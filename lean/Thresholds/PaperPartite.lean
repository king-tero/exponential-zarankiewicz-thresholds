import Thresholds.SidedLocalBounds

/-! Corollary 7 with a prescribed set of transversal base edges. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Paper
open Real

/-- The last part contains the apices. Each base part maps into its own host part. -/
theorem partite {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ (d : ℕ) (s N : Fin (d-1) → ℕ) (F : Finset (∀ i, Fin (s i)))
      (n t : ℕ) (a : ℝ), let S := F.card
      1 ≤ n → 2 ≤ S → 1 ≤ a → (∏ i, (N i : ℝ)^(s i)) ≤ (n : ℝ)^(a*S) →
      X ≤ (n : ℝ)^(1/(S : ℝ)) → (2 : ℝ)^((S : ℝ) + 40 * √(a*S)) < t →
      ∃ H : (∀ i, Fin (N i)) → Fin n → Prop,
        (∀ (f : ∀ i, Fin (s i) ↪ Fin (N i)) (c : Fin t ↪ Fin n),
          ¬ ∀ e ∈ F, ∀ j, H (fun i => f i (e i)) (c j)) ∧
        (1-ε) * (n : ℝ)^(1-1/(S : ℝ)) * (∏ i, (N i : ℝ)) ≤
          ((∑ x, {y | H x y}.ncard : ℕ) : ℝ) := by
  obtain ⟨X,hX⟩ := Sided.partite_uniform he
  refine ⟨X,?_⟩
  intro d s N F n t a S hn hS ha hp hx ht
  let E : Fin S ↪ (∀ i, Fin (s i)) :=
    F.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hplace : ((∏ i, N i ^ s i : ℕ) : ℝ) ≤ (n : ℝ)^(a*S) := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using hp
  obtain ⟨H,hH,hsize⟩ := hX (u := s) (v := N) hn hS ha (Or.inr hplace) hx ht E
  refine ⟨H,fun f c h => hH f c (fun i j => h _ (F.equivFin.symm i).property j),?_⟩
  rw [Nat.cast_prod, mul_right_comm, Sided.partite_edges] at hsize
  convert! hsize

end Thresholds.Paper
