import Thresholds.OffDefs
import Thresholds.ColourSym

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Off

open Module Thresholds.Clean Thresholds.Colour

variable {K X H : Type*} [Field K] [Fintype K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H] [DecidableEq X] {v : X → Dual K H} {U : Set X}

private theorem linear_uniform {V I : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype I] (F : V →ₗ[K] (I → K))
    (hs : Function.Surjective F) (z : I → K) :
    prob {g | F g = z} = 1 / (Fintype.card K : ℝ) ^ Fintype.card I := by
  obtain ⟨g, rfl⟩ := hs z
  have hk : {x | F x = F g}.ncard = Nat.card F.ker := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (F.toAddMonoidHom.fiberEquivKer g)
  have hd := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_pi] at hd
  rw [prob, hk, Module.natCard_eq_pow_finrank (K := K) (V := V),
    Module.natCard_eq_pow_finrank (K := K) (V := F.ker), ← hd, pow_add,
    Nat.card_eq_fintype_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  simpa only [one_mul] using mul_div_mul_right (1 : ℝ)
    ((Fintype.card K : ℝ) ^ Fintype.card I)
    (by positivity : (Fintype.card K : ℝ) ^ finrank K F.ker ≠ 0)

omit [Fintype K] in
private theorem prescribe {I V : Type*} [AddCommGroup V] [Module K V]
    {u : I → V} (hu : LinearIndependent K u) (c : I → K) :
    ∃ g : Dual K V, ∀ i, g (u i) = c i := by
  obtain ⟨g, hg⟩ := LinearMap.dualMap_surjective_of_injective
    (f := Finsupp.linearCombination K u) hu (Finsupp.linearCombination K c)
  refine ⟨g, fun i => ?_⟩
  have he := LinearMap.congr_fun hg (Finsupp.single i 1)
  simpa only [LinearMap.dualMap_apply, LinearMap.comp_apply,
    Finsupp.linearCombination_single, one_smul] using he

omit [FiniteDimensional K H] in
private theorem pairs_independent (hv : strong K v 16 U) {n : ℕ} (a : Fin n ↪ X) (ha : ∀ i, a i ∈ U)
    (E : Finset (Finset (Fin n))) (hE : E.card ≤ 16) (hcard : ∀ e ∈ E, e.card = 2) :
    LinearIndependent K (fun e : E => edgeProduct K v (e.val.map a)) := by
  let b := E.equivFin.symm
  let F (i : Fin E.card) := (b i).val.map a
  have hi : Function.Injective F :=
    (Finset.map_injective a).comp (Subtype.val_injective.comp b.injective)
  have hc (i : Fin E.card) : (F i).card = 3 - 1 :=
    (Finset.card_map a).trans (hcard _ (b i).property)
  have hq : 3 - 1 ≤ Fintype.card K := Fintype.one_lt_card
  have he : EdgeIndependent K v F := by
    intro D hD hsize
    let c := D.equivFin.symm
    apply (linearIndependent_equiv c).mp
    apply hv D.card (hsize.trans hE) (fun i => (c i).val) (Subtype.val_injective.comp c.injective)
    intro i
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (hD (c i).property)
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hj
    exact hx ▸ ha x
  exact (linearIndependent_equiv b).mp (symmetric_independent hi hc hq he)

/-- The restriction to any list of at most sixteen distinct unordered pairs
is uniform, including when the field has characteristic two. -/
theorem paint_uniform (hv : strong K v 16 U) {n : ℕ} (a : Fin n ↪ X) (ha : ∀ i, a i ∈ U) :
    uniformPairs (fun (G : Paint K H 2) (e : Finset (Fin n)) => paint v G (e.map a)) := by
  intro E hE hcard z
  have hc (e : E) : (e.val.map a).card = 2 := (Finset.card_map a).trans (hcard _ e.property)
  let F : Paint K H 2 →ₗ[K] (E → K) :=
    { toFun := fun G e => paint v G (e.val.map a)
      map_add' := by
        intro G G'
        ext e
        simp only [Pi.add_apply, paint, dite_eq_left (hc e), LinearMap.add_apply]
      map_smul' := by
        intro c G
        ext e
        simp only [RingHom.id_apply, Pi.smul_apply, paint, dite_eq_left (hc e), LinearMap.smul_apply] }
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨g, hg⟩ := prescribe (pairs_independent hv a ha E hE hcard) y
    refine ⟨g.comp (symPiece K (Dual K H) 2).subtype, funext fun e => ?_⟩
    change paint v _ (e.val.map a) = _
    rw [paint, dite_eq_left (hc e)]
    exact hg e
  have he : {G : Paint K H 2 | ∀ e : E, paint v G (e.val.map a) = z e} = {G | F G = z} := by
    ext G
    exact (funext_iff.symm : _ ↔ F G = z)
  rw [he, linear_uniform F hs z, Fintype.card_coe]

end Thresholds.Off
