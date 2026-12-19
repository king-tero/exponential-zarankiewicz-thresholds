import Thresholds.SidedUniform
import Thresholds.KST

/-! The sided maximum, with the row and column roles fixed. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Sided

open Real
variable {m n s t : ℕ}

/-- The matrix convention for z(m,n;s,t) in the article. -/
def z (m n s t : ℕ) : ℕ :=
  sSup (ones '' {A : Fin m → Fin n → Prop | avoids A s t})

theorem le_z {A : Fin m → Fin n → Prop} (h : avoids A s t) : ones A ≤ z m n s t :=
  le_csSup (Set.toFinite _).bddAbove ⟨A,h,rfl⟩

theorem z_attained (m n : ℕ) (hs : 0 < s) (ht : 0 < t) :
    ∃ A : Fin m → Fin n → Prop, avoids A s t ∧ ones A = z m n s t := by
  let A : Fin m → Fin n → Prop := fun _ _ => False
  have hA : avoids A s t := fun _ _ hf => hf ⟨0,hs⟩ ⟨0,ht⟩
  exact Nat.sSup_mem (s := ones '' {A : Fin m → Fin n → Prop | avoids A s t})
    ⟨_,A,hA,rfl⟩ (Set.toFinite _).bddAbove

theorem z_upper (m n : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (z m n s t : ℝ) ≤
      ((t-1:ℕ):ℝ)^(1/(s:ℝ))*m*(n:ℝ)^(1-1/(s:ℝ)) + ((s-1:ℕ):ℝ)*n := by
  obtain ⟨A,hA,h⟩ := z_attained m n hs ht
  exact h ▸ kst hs hA

theorem zarankiewicz_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ {m n s t : ℕ} {a : ℝ}, 1 ≤ n → 2 ≤ s → 1 ≤ a →
      (m : ℝ) ≤ (n : ℝ)^a → X ≤ (n : ℝ)^(1/(s:ℝ)) →
      (2 : ℝ)^((s:ℝ) + 40 * √(a*s)) < t →
      (1-ε) * (m : ℝ) * (n : ℝ)^(1-1/(s:ℝ)) ≤ (z m n s t : ℝ) := by
  obtain ⟨X,hX⟩ := sided_uniform he
  refine ⟨X,?_⟩
  intro m n s t a hn hs ha hm hx ht
  obtain ⟨A,hA,he⟩ := hX hn hs ha hm hx ht
  exact he.trans (Nat.cast_le.mpr (le_z hA))

end Thresholds.Sided

