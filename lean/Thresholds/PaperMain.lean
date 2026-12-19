import Thresholds.SidedNumber
import Thresholds.Ordinary

/-! Theorems 1–3 with the quantifiers, degree products and forbidden patterns expanded. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Paper
open Thresholds Real Filter
noncomputable section

def base : ℝ := 4 * ((135:ℝ)/16) ^ (1/(16:ℝ))

/-- Theorem 1 with the row and column roles fixed. -/
theorem matrix {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ (m n s t : ℕ) (a : ℝ), 1 ≤ n → 1 ≤ m → 2 ≤ s → 1 ≤ a →
      (m : ℝ) ≤ (n : ℝ)^a → X ≤ (n : ℝ)^(1/(s:ℝ)) →
      (2 : ℝ)^((s:ℝ) + 40 * √(a*s)) < t →
      ∃ A : Fin m → Fin n → Prop,
        (∀ (r : Fin s ↪ Fin m) (c : Fin t ↪ Fin n), ¬∀ i j, A (r i) (c j)) ∧
        (1-ε)*(m : ℝ)*(n : ℝ)^(1-1/(s:ℝ)) ≤ ((∑ i, {j | A i j}.ncard : ℕ) : ℝ) := by
  obtain ⟨X,hX⟩ := Sided.sided_uniform he
  exact ⟨X,fun _ _ _ _ _ hn _ hs ha hm hx ht => hX hn hs ha hm hx ht⟩

/-- Theorem 2 with a single simple graph excluding both orientations. -/
theorem ordinary {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ (n s t : ℕ), 1 ≤ n → 2 ≤ s → X ≤ (n:ℝ)^(1/(s:ℝ)) →
      base^s * (2:ℝ)^(84 * √(s:ℝ)) < t →
      ∃ G : SimpleGraph (Fin n),
        (∀ (r : Fin s ↪ Fin n) (c : Fin t ↪ Fin n), ¬∀ i j, G.Adj (r i) (c j)) ∧
        (∀ (r : Fin t ↪ Fin n) (c : Fin s ↪ Fin n), ¬∀ i j, G.Adj (r i) (c j)) ∧
        (1/2-ε)*(n:ℝ)^(2-1/(s:ℝ)) ≤ (G.edgeSet.ncard : ℝ) := by
  obtain ⟨X,hX⟩ := Colour.ordinary_uniform he
  refine ⟨X,?_⟩
  intro n s t hn hs hx ht
  have hnum := hX hn hs hx ht
  have ht0 : 0 < t := Nat.cast_pos (α := ℝ) |>.mp
    (lt_trans (by unfold base; positivity) ht)
  have hne : completeBipartiteGraph (Fin s) (Fin t) ≠ ⊥ := by
    intro h
    have hj : (completeBipartiteGraph (Fin s) (Fin t)).Adj
        (Sum.inl ⟨0,by omega⟩) (Sum.inr ⟨0,ht0⟩) := by simp
    rw [h] at hj
    exact hj
  obtain ⟨G,_,hg⟩ := SimpleGraph.exists_isExtremal_free (V := Fin n) hne
  have hf := (Colour.free_iff G s t).mpr hg.1
  refine ⟨G,hf,fun r c hr => hf c r (fun i j => (hr j i).symm),hnum.trans ?_⟩
  have hmax := (SimpleGraph.extremalNumber_le_iff (V := Fin n) _ G.edgeFinset.card).mpr hg.2
  rw [Fintype.card_fin, ← SimpleGraph.card_edgeSet, Set.fintypeCard_eq_ncard] at hmax
  exact Nat.cast_le.mpr hmax

def productBound (d S : ℕ) : ℕ :=
  let T : ℕ := (8*d-4)*S^2
  let w := 2 * ⌈√(6*(T:ℝ)/S)⌉₊ + ⌈√(√(24*(T:ℝ)))⌉₊
  let P := ⌈(S:ℝ)/16⌉₊
  let R := ⌈(S:ℝ)/4⌉₊
  if 32 ≤ S ∧ w ≤ 4*S then
    ⌊(2:ℝ)^(2*S+P+w) * (3/2)^R * (5/6)^P *
      ((∏ i ∈ Finset.Icc 1 w, terminalDegree T i : ℕ) : ℝ)⌋₊
  else (4*d*S^2)^S

/-- Theorem 3 on the subtype of sets of cardinality d. -/
theorem colouring {d : ℕ} (hd : 2 ≤ d) :
    (∃ C : ℝ, 0 < C ∧ (d = 2 → C = 84) ∧ ∀ S : ℕ, 2 ≤ S →
      4^S ≤ productBound d S ∧ (productBound d S : ℝ) ≤ base^S * 2^(C*√(S:ℝ))) ∧
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → q.Prime → ∀ S : ℕ, 2 ≤ S →
      ∃ n : ℕ, |(n:ℝ) - (q:ℝ)^S| ≤ 2*(q:ℝ)^S / √(q:ℝ) ∧
      ∃ χ : {D : Finset (Fin n) // D.card = d} → Fin q,
        ∀ E : Fin S → Finset (Fin n), Function.Injective E →
        (∀ i, (E i).card = d-1) → ∀ γ : Fin S → Fin q,
        {x | (∀ i, x ∉ E i) ∧ ∀ i, ∃ h : (insert x (E i)).card = d,
            χ ⟨insert x (E i), h⟩ = γ i}.ncard ≤ productBound d S := by
  obtain ⟨hc,hq⟩ := Colour.simultaneous_colouring hd
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp hq
  refine ⟨hc,Q,?_⟩
  intro q hq hp S hS
  obtain ⟨n,hn,χ,hχ⟩ := hQ q hq hp.isPrimePow S hS
  refine ⟨n,hn,fun D => χ D.val,?_⟩
  intro E hE hcard γ
  apply le_trans _ (hχ E hE hcard (fun _ => Set.subset_univ _) γ)
  refine Set.ncard_le_ncard ?_
  exact fun x hx => ⟨Set.mem_univ x,hx.1,fun i => (hx.2 i).choose_spec⟩

theorem sided_product {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ (m n s t : ℕ) (a : ℝ), 1 ≤ n → 1 ≤ m → 2 ≤ s → 1 ≤ a →
      (m : ℝ) ≤ (n : ℝ)^a → X ≤ (n : ℝ)^(1/(s:ℝ)) →
      let T : ℕ := ⌈2 * a * (s:ℝ)^2⌉₊
      let w := ⌈√(6*(T:ℝ)/s)⌉₊ + ⌈√(√(24*(T:ℝ)))⌉₊
      2^(s+w) * (∏ i ∈ Finset.Icc 1 w, terminalDegree T i) < t →
      (1-ε)*(m : ℝ)*(n : ℝ)^(1-1/(s:ℝ)) ≤ (Sided.z m n s t : ℝ) := by
  obtain ⟨X,hX⟩ := Sided.sided_product he
  refine ⟨X,?_⟩
  intro m n s t a hn _ hs ha hm hx T w ht
  obtain ⟨A,hA,hden⟩ := hX hn hs ha hm hx ht
  exact hden.trans (Nat.cast_le.mpr (Sided.le_z hA))

theorem extension_size {n d : ℕ} (hd : 2 ≤ d) {E : Finset (Fin n)} (he : E.card = d-1)
    {x : Fin n} (h : x ∉ E) : (insert x E).card = d := by
  rw [Finset.card_insert_of_notMem h, he, Nat.sub_add_cancel (by omega)]

theorem terminal {i T : ℕ} (hi : 1 ≤ i) :
    IsLeast {j | 4 ≤ j ∧ T ≤ (i+j).choose i} (terminalDegree T i) :=
  ⟨terminalDegree_spec _ hi, fun _ h => terminalDegree_le hi h.1 h.2⟩

theorem graph_level {s : ℕ} (hs : 2 ≤ s) : productBound 2 s = ordinaryWidth s :=
  Colour.level_two hs

end
end Thresholds.Paper
