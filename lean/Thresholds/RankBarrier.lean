import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds

open Module Submodule

variable {F : Type*} [Field F] {s N B a c : ℕ}

/-- Count scalar multiples after projection onto the first c + 2 coordinates.
A fibre gives distinct indices in the inverse image of a line, including any
indices whose projection vanished. -/
private theorem projection_count [Fintype F] (v : Fin N → Fin B → F) (hB : c + 2 ≤ B)
    (hrank : ∀ T : Finset (Fin N), T.card = s →
      B ≤ Set.finrank F (Set.range fun i : T => v i) + c) :
    N * (Fintype.card F - 1) ≤ Fintype.card F ^ (c + 2) * (s - 1) := by
  classical
  by_contra! h
  let proj := LinearMap.funLeft F F (Fin.castLE hB)
  have hsur : Function.Surjective proj :=
    LinearMap.funLeft_surjective_of_injective F F _ (Fin.castLE_injective hB)
  have hker := proj.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, finrank_pi, finrank_pi,
    Fintype.card_fin, Fintype.card_fin] at hker
  let u (i : Fin N) := if proj (v i) = 0 then fun _ => (1 : F) else proj (v i)
  have hu (i : Fin N) : u i ≠ 0 := by
    unfold u
    split
    · intro he
      have := congrFun he (0 : Fin (c + 2))
      simp at this
    · assumption
  let f (p : Fin N × Fˣ) := (p.2 : F) • u p.1
  have hcard : Fintype.card (Fin (c + 2) → F) * (s - 1) < Fintype.card (Fin N × Fˣ) := by
    simpa [Fintype.card_fun, Fintype.card_units] using h
  obtain ⟨x, hx⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f hcard
  let A := Finset.univ.filter fun p : Fin N × Fˣ => f p = x
  change s - 1 < A.card at hx
  have hinj : Set.InjOn Prod.fst (A : Set (Fin N × Fˣ)) := by
    rintro ⟨i, α⟩ hi ⟨j, β⟩ hj hij
    change i = j at hij
    subst j
    have he := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    exact Prod.ext rfl (Units.ext (smul_left_injective F (hu i) he))
  have hsize : s ≤ (A.image Prod.fst).card := by
    rw [Finset.card_image_of_injOn hinj]
    omega
  obtain ⟨T, hsub, hT⟩ := Finset.exists_subset_card_eq hsize
  obtain ⟨z, hz⟩ := hsur x
  have hspan : span F (Set.range fun i : T => v i) ≤ F ∙ z ⊔ proj.ker := by
    rw [← Submodule.comap_map_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨⟨j, α⟩, hj, hji⟩ := Finset.mem_image.mp (hsub i.property)
    change j = i.val at hji
    subst j
    apply Submodule.mem_comap.mpr
    by_cases hv : proj (v i) = 0
    · rw [hv]
      exact zero_mem _
    · apply (Submodule.smul_mem_iff _ α.ne_zero).mp
      have he : (α : F) • proj (v i) = x := by
        simpa [f, u, hv] using (Finset.mem_filter.mp hj).2
      rw [he]
      exact ⟨z, Submodule.mem_span_singleton_self _, hz⟩
  have hline : finrank F (F ∙ z) ≤ 1 := finrank_span_le_card ({z} : Set (Fin B → F))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ z) proj.ker
  have hmono := Submodule.finrank_mono hspan
  have hr := hrank T hT
  unfold Set.finrank at hr
  omega

/-- The coefficient at the first index recovers that index and its scalar,
even when the second indices on the two sides coincide. -/
private theorem first_term {ι : Type*} {w : ι → Fin B → F} (hw : LinearIndependent F w)
    {i j k l : ι} {α β γ δ : Fˣ} (hij : i ≠ j) (hil : i ≠ l)
    (he : (α : F) • w i + (β : F) • w j = (γ : F) • w k + (δ : F) • w l) :
    i = k ∧ α = γ := by
  have hf : Finsupp.single i (α : F) + Finsupp.single j (β : F) =
      Finsupp.single k (γ : F) + Finsupp.single l (δ : F) := by
    apply hw.finsuppLinearCombination_injective
    simpa only [map_add, Finsupp.linearCombination_single] using he
  have ha := DFunLike.congr_fun hf i
  rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hil, add_zero, add_zero] at ha
  by_cases hik : i = k
  · subst k
    rw [Finsupp.single_eq_same] at ha
    exact ⟨rfl, Units.ext ha⟩
  · rw [Finsupp.single_eq_of_ne hik] at ha
    exact (α.ne_zero ha).elim

/-- Use disjoint sets of indices for the two summands to count ordered pairs
without having to divide by the symmetry exchanging the summands. -/
private theorem pair_count [Fintype F] (v : Fin N → Fin B → F) (hs : 4 ≤ s) (hsN : s ≤ N)
    (hind : ∀ T : Finset (Fin N), T.card = s → LinearIndependent F (fun i : T => v i))
    {m : ℕ} (hm : m + m ≤ N) :
    (m * (Fintype.card F - 1)) ^ 2 ≤ Fintype.card F ^ B := by
  classical
  obtain ⟨e⟩ : Nonempty ((Fin m ⊕ Fin m) ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let L (i : Fin m) := e (.inl i)
  let R (j : Fin m) := e (.inr j)
  have hdis (i j : Fin m) : L i ≠ R j := by
    intro he
    cases e.injective he
  let f (p : (Fin m × Fˣ) × (Fin m × Fˣ)) :=
    (p.1.2 : F) • v (L p.1.1) + (p.2.2 : F) • v (R p.2.1)
  have hinj : Function.Injective f := by
    rintro ⟨⟨i, α⟩, j, β⟩ ⟨⟨k, γ⟩, l, δ⟩ he
    let U : Finset (Fin N) := {L i, R j, L k, R l}
    have hU : U.card ≤ s := Finset.card_le_four.trans hs
    obtain ⟨T, hsub, _, hT⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ U) hU (by simpa using hsN)
    let i' : T := ⟨L i, hsub (by simp [U])⟩
    let j' : T := ⟨R j, hsub (by simp [U])⟩
    let k' : T := ⟨L k, hsub (by simp [U])⟩
    let l' : T := ⟨R l, hsub (by simp [U])⟩
    have hij : i' ≠ j' := fun h => hdis i j (congrArg Subtype.val h)
    have hil : i' ≠ l' := fun h => hdis i l (congrArg Subtype.val h)
    have hkj : k' ≠ j' := fun h => hdis k j (congrArg Subtype.val h)
    change (α : F) • v i' + (β : F) • v j' = (γ : F) • v k' + (δ : F) • v l' at he
    obtain ⟨hik, hag⟩ := first_term (hind T hT) (k := k') hij hil he
    rw [add_comm, add_comm ((γ : F) • v k')] at he
    obtain ⟨hjl, hbd⟩ := first_term (hind T hT) (k := l') hij.symm hkj.symm he
    have hleft : i = k := Sum.inl.inj (e.injective (congrArg Subtype.val hik))
    have hright : j = l := Sum.inr.inj (e.injective (congrArg Subtype.val hjl))
    exact Prod.ext (Prod.ext hleft hag) (Prod.ext hright hbd)
  simpa [Fintype.card_units, Fintype.card_fun, pow_two] using Fintype.card_le_of_injective f hinj

/-- The finite-field rank obstruction in Theorem 12, with a = h(θ) and c = h(2θ).
The indexed vectors may coincide and may be zero. -/
theorem rank_barrier [Fintype F] (v : Fin N → Fin B → F) (hs : 4 ≤ s)
    (hN : 2 * (s - 1) * Fintype.card F ^ (s - 2) < N) (hB : s + c ≤ B + a)
    (hrank : ∀ T : Finset (Fin N), T.card = s →
      B ≤ Set.finrank F (Set.range fun i : T => v i) + c) :
    s - 1 ≤ a + c := by
  by_contra! hsmall
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hq0 : 0 < q := by omega
  have hp : 0 < q ^ (s - 2) := Nat.pow_pos hq0
  change 2 * (s - 1) * q ^ (s - 2) < N at hN
  have hc : s - 2 ≤ c := by
    by_contra! hc
    have hpow := Nat.pow_le_pow_right hq0 (show c + 1 ≤ s - 2 by omega)
    apply (not_lt_of_ge (projection_count v (by omega : c + 2 ≤ B) hrank))
    calc
      q ^ (c + 2) * (s - 1) = q ^ (c + 1) * q * (s - 1) := by rw [pow_succ q (c + 1)]
      _ ≤ q ^ (s - 2) * (2 * (q - 1)) * (s - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hpow (by omega))
      _ = 2 * (s - 1) * q ^ (s - 2) * (q - 1) := by ring
      _ < N * (q - 1) := Nat.mul_lt_mul_of_pos_right hN (by omega)
  have hsN : s ≤ N := by
    have := Nat.mul_le_mul_left (2 * (s - 1)) hp
    omega
  have hind (T : Finset (Fin N)) (hT : T.card = s) :
      LinearIndependent F (fun i : T => v i) := by
    rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_coe, hT]
    have := hrank T hT
    omega
  have hdim : B = (s - 2 + 1) * 2 := by
    obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq
      (show s ≤ (Finset.univ : Finset (Fin N)).card by simpa using hsN)
    have hle := finrank_range_le_card (R := F) (fun i : T => v i)
    rw [Fintype.card_coe, hT] at hle
    have := hrank T hT
    omega
  let m := 3 * q ^ (s - 2)
  have hm : m + m ≤ N := by
    have := Nat.mul_le_mul_right (q ^ (s - 2)) (show 6 ≤ 2 * (s - 1) by omega)
    unfold m
    omega
  have hpair : (m * (q - 1)) ^ 2 ≤ q ^ B := pair_count v hs hsN hind hm
  rw [hdim, pow_mul, pow_succ] at hpair
  apply (not_lt_of_ge hpair)
  apply Nat.pow_lt_pow_left _ (by decide)
  calc
    q ^ (s - 2) * q < q ^ (s - 2) * (3 * (q - 1)) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hp
    _ = m * (q - 1) := by unfold m; ring

end Thresholds
