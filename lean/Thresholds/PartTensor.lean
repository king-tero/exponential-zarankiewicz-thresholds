import Thresholds.PartDefs
import Thresholds.ColourSym

/-! Specializing a multilinear colouring in one part gives an arbitrary list of equations. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Partite

open Module Finset

abbrev Ink (K H : Type*) (d : ℕ) := (Fin d → H) → K

variable {K X H : Type*} [Field K] [AddCommGroup H] [Module K H] {d S J : ℕ}

/-- Repetitions in the list impose the same prescribed value. -/
private theorem prescribe [FiniteDimensional K H] {v : X → Dual K H} {Y : Set X} {u : Fin S → X}
    (hs : (Set.range u).ncard ≤ J) (hY : ∀ i, u i ∈ Y) (hu : Colour.strong K v J Y)
    (c : X → K) : ∃ h : H, ∀ i, v (u i) h = c (u i) := by
  let D := Set.range u
  let z (x : D) := v x.val
  have hi : LinearIndependent K z := by
    let e := (Finite.equivFin D).symm
    apply (linearIndependent_equiv e).mp
    have hc : Nat.card D ≤ J := by rw [Nat.card_coe_set_eq]; exact hs
    apply hu _ hc (fun i => (e i).val) (Subtype.val_injective.comp e.injective)
    intro i
    obtain ⟨j, hj⟩ := (e i).property
    exact hj ▸ hY j
  obtain ⟨g, hg⟩ := LinearMap.dualMap_surjective_of_injective
    (f := Finsupp.linearCombination K z) hi (Finsupp.linearCombination K (fun x : D => c x.val))
  refine ⟨(Module.evalEquiv K H).symm g, fun i => ?_⟩
  rw [Module.apply_evalEquiv_symm_apply]
  let x : D := ⟨u i, i, rfl⟩
  have he := LinearMap.congr_fun hg (Finsupp.single x 1)
  simpa only [LinearMap.dualMap_apply, LinearMap.comp_apply,
    Finsupp.linearCombination_single, one_smul] using he

/-- Outside p the product isolates the requested row, leaving the value at p free. -/
private theorem isolate [FiniteDimensional K H] {v : X → Dual K H} {Y : Set X}
    {p : Fin d} {E : Fin S → Fin d → X} (hi : distinct p E) (hs : short p E J)
    (hY : ∀ i a, a ≠ p → E i a ∈ Y) (hu : Colour.strong K v J Y) (k : Fin S) (h : H) :
    ∃ a : Fin d → H, a p = h ∧ ∀ i,
      (∏ j ∈ univ.erase p, v (E i j) (a j)) = if i = k then 1 else 0 := by
  classical
  have select (j : Fin d) (hj : j ≠ p) :
      ∃ w : H, ∀ i, v (E i j) w = if E i j = E k j then 1 else 0 :=
    prescribe (hs j hj) (fun i => hY i j hj) hu (fun x => if x = E k j then 1 else 0)
  choose! w hw using select
  refine ⟨Function.update w p h, Function.update_self _ _ _, fun i => ?_⟩
  split
  · subst i
    refine prod_eq_one fun j hj => ?_
    have hne := (mem_erase.mp hj).1
    rw [Function.update_of_ne hne, hw j hne, ite_eq_left rfl]
  · rename_i hik
    have hex : ¬ ∀ j, j ≠ p → E i j = E k j := fun he => hik (hi i k he)
    push Not at hex
    obtain ⟨j, hj, hne⟩ := hex
    refine prod_eq_zero (mem_erase.mpr ⟨hj, mem_univ _⟩) ?_
    rw [Function.update_of_ne hj, hw j hj, ite_eq_right hne]

variable [Fintype H]

def paint (v : X → Dual K H) (G : Ink K H d) (x : Fin d → X) : K :=
  ∑ a : Fin d → H, G a * ∏ i, v (x i) (a i)

private def contract (v : X → Dual K H) (p : Fin d) (E : Fin S → Fin d → X) :
    Ink K H d →ₗ[K] (Fin S → H) where
  toFun G i := ∑ a : Fin d → H, (G a * ∏ j ∈ univ.erase p, v (E i j) (a j)) • a p
  map_add' G G' := by
    funext i
    simp only [Pi.add_apply, add_mul, add_smul, sum_add_distrib]
  map_smul' c G := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_sum, ← mul_smul, mul_assoc]

private theorem contract_apply (v : X → Dual K H) (p : Fin d) (E : Fin S → Fin d → X)
    (G : Ink K H d) (i : Fin S) (x : X) :
    v x (contract v p E G i) = paint v G (Function.update (E i) p x) := by
  simp only [contract, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul, paint]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_assoc, ← prod_erase_mul univ (fun j => v (Function.update (E i) p x j) (a j))
    (mem_univ p), Function.update_self]
  refine congrArg (G a * ·) (congrArg (· * v x (a p)) (prod_congr rfl ?_))
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem tensor [FiniteDimensional K H] {v : X → Dual K H} {Y : Set X}
    {p : Fin d} {E : Fin S → Fin d → X} (hi : distinct p E) (hs : short p E J)
    (hY : ∀ i a, a ≠ p → E i a ∈ Y) (hu : Colour.strong K v J Y) :
    ∃ A : Ink K H d →ₗ[K] (Fin S → H), Function.Surjective A ∧
      ∀ G i x, v x (A G i) = paint v G (Function.update (E i) p x) := by
  classical
  refine ⟨contract v p E, ?_, contract_apply v p E⟩
  intro y
  choose a ha hsel using fun k => isolate hi hs hY hu k (y k)
  let G (k : Fin S) : Ink K H d := fun b => if b = a k then 1 else 0
  have hG (k i : Fin S) : contract v p E (G k) i = if i = k then y k else 0 := by
    simp only [contract, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.sum_eq_single (a k)]
    · simp only [G, ite_eq_left rfl, one_mul, hsel k i, ha k]
      split <;> simp
    · intro b hb
      simp [G, hb]
  refine ⟨∑ k, G k, ?_⟩
  rw [map_sum]
  funext i
  rw [Finset.sum_apply]
  simp [hG]

end Thresholds.Partite
