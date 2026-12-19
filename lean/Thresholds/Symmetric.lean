import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Lemma 11. The degree-d piece is the span of products of d generators in
the free commutative algebra. All duals and ranks are over the given finite field. -/

namespace Thresholds
noncomputable section
open Finset Module

variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] {S d : ℕ}

/-- The ambient points appearing in the list. -/
def edgeUnion [DecidableEq X] (E : Fin S → Finset X) : Finset X := univ.biUnion E

/-- The vector attached to an edge, before applying the random functional. -/
def edgeProduct (K : Type*) [Field K] [Module K V] (v : X → V) (e : Finset X) :
    SymmetricAlgebra K V := ∏ x ∈ e, SymmetricAlgebra.ι K V (v x)

private theorem lift_edgeProduct (f : Dual K V) (v : X → V) (e : Finset X) :
    SymmetricAlgebra.lift f (edgeProduct K v e) = ∏ x ∈ e, f (v x) := by
  simp only [edgeProduct, map_prod, SymmetricAlgebra.lift_ι_apply]

/-- Choose a transversal of all edges except i, disjoint from the i-th edge. -/
private theorem edge_transversal [DecidableEq X] (E : Fin S → Finset X)
    (hinj : Function.Injective E) (hcard : ∀ i, (E i).card = d - 1) (i : Fin S) :
    ∃ F : Finset X, F ⊆ edgeUnion E ∧ F.card < S ∧
      (∀ x ∈ E i, x ∉ F) ∧ ∀ j, j ≠ i → ∃ x ∈ E j, x ∈ F := by
  let J := (univ : Finset (Fin S)).erase i
  have aux (j : J) : ∃ x ∈ E j, x ∉ E i := by
    apply Finset.not_subset.mp
    intro h
    exact (mem_erase.mp j.property).1 (hinj (eq_of_subset_of_card_le h (by rw [hcard, hcard])))
  choose f hf hfi using aux
  refine ⟨univ.image f, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨j, mem_univ _, hf j⟩
  · apply lt_of_le_of_lt card_image_le
    rw [card_univ, Fintype.card_coe]
    unfold J
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hi := i.isLt
    omega
  · intro x hx h
    obtain ⟨j, _, rfl⟩ := mem_image.mp h
    exact hfi j hx
  · intro j hj
    let k : J := ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩⟩
    exact ⟨f k, hf k, mem_image_of_mem f (mem_univ k)⟩

/-- When a new vector is killed, vary g + t f. Each previous vector forbids
at most one scalar t, so equality between the set size and field size is allowed. -/
private theorem avoid_hyperplanes [Fintype K] (U : Submodule K V) (v : X → V)
    (e : Finset X) (hq : e.card ≤ Fintype.card K) (hout : ∀ x ∈ e, v x ∉ U) :
    ∃ f ∈ U.dualAnnihilator, ∀ x ∈ e, f (v x) ≠ 0 := by
  classical
  induction e using Finset.induction_on with
  | empty => exact ⟨0, U.dualAnnihilator.zero_mem, by simp⟩
  | @insert x e hx ih =>
    rw [card_insert_of_notMem hx] at hq
    obtain ⟨f, hf, hf'⟩ := ih (by omega) (fun y hy => hout y (mem_insert_of_mem hy))
    by_cases h : f (v x) = 0
    · have hg : ¬∀ g ∈ U.dualAnnihilator, g (v x) = 0 := by
        rw [Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
        exact hout x (mem_insert_self _ _)
      push Not at hg
      obtain ⟨g, hg, hg'⟩ := hg
      let bad (y : X) := -(g (v y)) / f (v y)
      have hbad : (e.image bad).card < (univ : Finset K).card :=
        card_image_le.trans_lt (by rw [card_univ]; omega)
      obtain ⟨t, _, ht⟩ := exists_mem_notMem_of_card_lt_card hbad
      refine ⟨g + t • f, U.dualAnnihilator.add_mem hg (U.dualAnnihilator.smul_mem t hf), ?_⟩
      intro y hy
      rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases mem_insert.mp hy with rfl | hy
      · simpa [h] using hg'
      · intro heq
        apply ht
        apply mem_image.mpr
        exact ⟨y, hy, ((eq_div_iff (hf' y hy)).mpr (eq_neg_of_add_eq_zero_right heq)).symm⟩
    · exact ⟨f, hf, by simpa only [forall_mem_insert] using And.intro h hf'⟩


section Separation
variable [DecidableEq X] [Fintype K]

/-- Independence is required only for subsets of the union, up to size S. -/
def EdgeIndependent (K : Type*) [Field K] [Module K V] (v : X → V)
    (E : Fin S → Finset X) : Prop :=
  ∀ F : Finset X, F ⊆ edgeUnion E → F.card ≤ S → LinearIndepOn K v (F : Set X)

theorem symmetric_separator {v : X → V} {E : Fin S → Finset X}
    (hinj : Function.Injective E) (hcard : ∀ i, (E i).card = d - 1)
    (hq : d - 1 ≤ Fintype.card K) (hli : EdgeIndependent K v E) (i : Fin S) :
    ∃ f : Dual K V, SymmetricAlgebra.lift f (edgeProduct K v (E i)) ≠ 0 ∧
      ∀ j, j ≠ i → SymmetricAlgebra.lift f (edgeProduct K v (E j)) = 0 := by
  obtain ⟨F, hF, hsize, hdisj, hmeet⟩ := edge_transversal E hinj hcard i
  let U := Submodule.span K (v '' (F : Set X))
  have hout (x : X) (hx : x ∈ E i) : v x ∉ U := by
    have h₁ : insert x F ⊆ edgeUnion E :=
      insert_subset (mem_biUnion.mpr ⟨i, mem_univ _, hx⟩) hF
    have h₂ : (insert x F).card ≤ S := (card_insert_le _ _).trans hsize
    have hl := hli _ h₁ h₂
    rw [coe_insert] at hl
    exact hl.notMem_span_of_insert (hdisj x hx)
  obtain ⟨f, hf, hf'⟩ := avoid_hyperplanes U v (E i) (by rw [hcard]; exact hq) hout
  refine ⟨f, by rw [lift_edgeProduct]; exact prod_ne_zero_iff.mpr hf', ?_⟩
  intro j hj
  obtain ⟨x, hx, hx'⟩ := hmeet j hj
  rw [lift_edgeProduct]
  exact prod_eq_zero hx ((Submodule.mem_dualAnnihilator f).mp hf (v x)
    (Submodule.subset_span ⟨x, hx', rfl⟩))

/-- The (d-1)-fold products Pᵢ are linearly independent in the symmetric algebra. -/
theorem symmetric_independent {v : X → V} {E : Fin S → Finset X}
    (hinj : Function.Injective E) (hcard : ∀ i, (E i).card = d - 1)
    (hq : d - 1 ≤ Fintype.card K) (hli : EdgeIndependent K v E) :
    LinearIndependent K (fun i => edgeProduct K v (E i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  obtain ⟨f, hfi, hfj⟩ := symmetric_separator hinj hcard hq hli i
  have hh := congrArg (SymmetricAlgebra.lift f).toLinearMap h
  rw [map_sum, map_zero] at hh
  simp only [map_smul, AlgHom.toLinearMap_apply, smul_eq_mul] at hh
  rw [sum_eq_single i (fun j _ hj => by rw [hfj j hj, mul_zero])
    (fun hi => (hi (mem_univ i)).elim)] at hh
  exact (mul_eq_zero.mp hh).resolve_right hfi

end Separation


/-- The homogeneous component Symᵈ(V), realised as a subspace of Sym(V). -/
def symPiece (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (d : ℕ) :
    Submodule K (SymmetricAlgebra K V) :=
  Submodule.span K (Set.range fun t : Fin d → V => ∏ j, SymmetricAlgebra.ι K V (t j))

instance symPiece_finite [Finite K] [FiniteDimensional K V] :
    FiniteDimensional K (symPiece K V d) := by
  let : Finite V := Module.finite_of_finite K
  exact FiniteDimensional.span_of_finite K (Set.finite_range _)

/-- Reindex an edge by a finite ordinal, then insert one more generator. -/
theorem edgeProduct_mul_mem (K : Type*) [Field K] [Module K V] (v : X → V)
    (e : Finset X) (he : e.card + 1 = d) (z : V) :
    edgeProduct K v e * SymmetricAlgebra.ι K V z ∈ symPiece K V d := by
  subst d
  let a : Fin e.card ≃ e := (Fintype.equivFinOfCardEq (Fintype.card_coe e)).symm
  let t : Fin e.card → V := fun i => v (a i)
  apply Submodule.subset_span
  refine ⟨Fin.cons z t, ?_⟩
  dsimp only
  rw [Fin.prod_univ_succ, Fin.cons_zero, mul_comm]
  simp only [Fin.cons_succ]
  congr 1
  change (∏ i, SymmetricAlgebra.ι K V (t i)) = ∏ x ∈ e, SymmetricAlgebra.ι K V (v x)
  rw [← prod_attach e]
  exact Fintype.prod_equiv a _ (fun x : e => SymmetricAlgebra.ι K V (v x)) (fun _ => rfl)

/-- Multiplication by a fixed edge product on degree one. -/
def symInsert (K : Type*) [Field K] [Module K V] (v : X → V) (e : Finset X)
    (he : e.card + 1 = d) : V →ₗ[K] symPiece K V d :=
  ((Algebra.lmul K _ (edgeProduct K v e)).comp (SymmetricAlgebra.ι K V)).codRestrict
    (symPiece K V d) (edgeProduct_mul_mem K v e he)

/-- Send a degree-d functional G to the S forms z ↦ G(Pᵢ z). -/
def symSpecialize (K : Type*) [Field K] [Module K V] (v : X → V) (E : Fin S → Finset X)
    (hd : 1 ≤ d) (hcard : ∀ i, (E i).card = d - 1) :
    Dual K (symPiece K V d) →ₗ[K] (Fin S → Dual K V) :=
  LinearMap.pi fun i => LinearMap.lcomp K K
    (symInsert K v (E i) (show (E i).card + 1 = d by rw [hcard]; omega))

private def symTest (d : ℕ) (f : Dual K V) : Dual K (symPiece K V d) :=
  (SymmetricAlgebra.lift f).toLinearMap.domRestrict _

private theorem symSpecialize_test (v : X → V) (E : Fin S → Finset X)
    (hd : 1 ≤ d) (hcard : ∀ i, (E i).card = d - 1) (f : Dual K V) (i : Fin S) (z : V) :
    symSpecialize K v E hd hcard (symTest d f) i z =
      SymmetricAlgebra.lift f (edgeProduct K v (E i)) * f z := by
  change SymmetricAlgebra.lift f (edgeProduct K v (E i) * SymmetricAlgebra.ι K V z) = _
  rw [map_mul, SymmetricAlgebra.lift_ι_apply]


section Rank
variable [DecidableEq X] {v : X → V} {E : Fin S → Finset X}

/-- Span of the σ evaluation vectors occurring in the given edges. -/
def edgeSpan (K : Type*) [Field K] [Module K V] (v : X → V) (E : Fin S → Finset X) :
    Submodule K V := Submodule.span K (v '' (edgeUnion E : Set X))

theorem edgeSpan_finrank_le (K : Type*) [Field K] [Module K V]
    (v : X → V) (E : Fin S → Finset X) :
    finrank K (edgeSpan K v E) ≤ (edgeUnion E).card := by
  classical
  unfold edgeSpan
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card _).trans card_image_le

private theorem lift_add_annihilator (f g : Dual K V)
    (hg : g ∈ (edgeSpan K v E).dualAnnihilator) (i : Fin S) :
    SymmetricAlgebra.lift (f + g) (edgeProduct K v (E i)) =
      SymmetricAlgebra.lift f (edgeProduct K v (E i)) := by
  rw [lift_edgeProduct, lift_edgeProduct]
  refine prod_congr rfl fun x hx => ?_
  have hu : v x ∈ edgeSpan K v E :=
    Submodule.subset_span ⟨x, mem_biUnion.mpr ⟨i, mem_univ _, hx⟩, rfl⟩
  rw [LinearMap.add_apply, (Submodule.mem_dualAnnihilator _).mp hg _ hu, add_zero]

variable [Fintype K]

/-- The range contains every tuple of forms vanishing on U. Subtracting the
two multiplicative evaluations at fᵢ + gᵢ and fᵢ isolates gᵢ in coordinate i. -/
theorem symmetric_mem_range (hd : 1 ≤ d)
    (hinj : Function.Injective E) (hcard : ∀ i, (E i).card = d - 1)
    (hq : d - 1 ≤ Fintype.card K) (hli : EdgeIndependent K v E)
    (g : Fin S → Dual K V) (hg : ∀ i, g i ∈ (edgeSpan K v E).dualAnnihilator) :
    g ∈ LinearMap.range (symSpecialize K v E hd hcard) := by
  classical
  choose f hf hf' using symmetric_separator hinj hcard hq hli
  let c (i j : Fin S) := SymmetricAlgebra.lift (f i) (edgeProduct K v (E j))
  let G (i : Fin S) := (c i i)⁻¹ • (symTest d (f i + g i) - symTest d (f i))
  let A := symSpecialize K v E hd hcard
  have htest (i j : Fin S) (z : V) : A (G i) j z = (c i i)⁻¹ * (c i j * g i z) := by
    simp only [A, G, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, symSpecialize_test,
      lift_add_annihilator _ _ (hg i), LinearMap.add_apply]
    unfold c
    ring
  refine ⟨∑ i, G i, ?_⟩
  change A (∑ i, G i) = g
  rw [map_sum]
  ext j z
  simp only [Finset.sum_apply, LinearMap.sum_apply, htest]
  rw [sum_eq_single j]
  · exact inv_mul_cancel_left₀ (hf j) _
  · intro i _ hij
    simp only [c, hf' i j (Ne.symm hij), zero_mul, mul_zero]
  · exact fun hj => (hj (mem_univ j)).elim

variable [FiniteDimensional K V]

private theorem finrank_fin_fun (K Y : Type*) [Field K] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] (n : ℕ) : finrank K (Fin n → Y) = n * finrank K Y := by
  rw [Module.finrank_pi_fintype]
  simp

theorem symmetric_rank_annihilator (hd : 1 ≤ d)
    (hinj : Function.Injective E) (hcard : ∀ i, (E i).card = d - 1)
    (hq : d - 1 ≤ Fintype.card K) (hli : EdgeIndependent K v E) :
    S * finrank K (edgeSpan K v E).dualAnnihilator ≤
      finrank K (LinearMap.range (symSpecialize K v E hd hcard)) := by
  let W := (edgeSpan K v E).dualAnnihilator
  let a : (Fin S → W) →ₗ[K] (Fin S → Dual K V) :=
    LinearMap.pi fun i => W.subtype.comp (LinearMap.proj i)
  have ha : Function.Injective a := by
    intro g g' h
    exact funext fun i => Subtype.ext (congrFun h i)
  have hle : LinearMap.range a ≤ LinearMap.range (symSpecialize K v E hd hcard) := by
    rintro _ ⟨g, rfl⟩
    exact symmetric_mem_range hd hinj hcard hq hli _ (fun i => (g i).property)
  have h := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj ha] at h
  exact (finrank_fin_fun K W S).symm.trans_le h

theorem symmetric_rank (hd : 1 ≤ d)
    (hinj : Function.Injective E) (hcard : ∀ i, (E i).card = d - 1)
    (hq : d - 1 ≤ Fintype.card K) (hli : EdgeIndependent K v E) :
    S * (finrank K V - (edgeUnion E).card) ≤
      finrank K (LinearMap.range (symSpecialize K v E hd hcard)) := by
  apply le_trans _ (symmetric_rank_annihilator hd hinj hcard hq hli)
  apply Nat.mul_le_mul_left
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (edgeSpan K v E)
  have he := edgeSpan_finrank_le K v E
  omega

theorem symmetric_codim (hd : 1 ≤ d)
    (hinj : Function.Injective E) (hcard : ∀ i, (E i).card = d - 1)
    (hq : d - 1 ≤ Fintype.card K) (hli : EdgeIndependent K v E) :
    finrank K ((Fin S → Dual K V) ⧸ LinearMap.range (symSpecialize K v E hd hcard))
      ≤ S * (edgeUnion E).card := by
  have h := symmetric_rank hd hinj hcard hq hli
  have hsum := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (symSpecialize K v E hd hcard))
  rw [finrank_fin_fun, Subspace.dual_finrank_eq] at hsum
  rw [Nat.mul_sub] at h
  omega

end Rank

section Translation
variable {Y Z : Type*} [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

private theorem shifted_image (L : Y →ₗ[K] Z) (c : Z) :
    Set.range (fun G => L G - c) = (AffineSubspace.mk' (-c) L.range : Set Z) := by
  ext z
  change (∃ G, L G - c = z) ↔ z ∈ AffineSubspace.mk' (-c) L.range
  rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_neg_eq_add, LinearMap.mem_range]
  simp only [sub_eq_iff_eq_add]

private theorem shifted_fiber (L : Y →ₗ[K] Z) (c z : Z)
    (hz : z ∈ AffineSubspace.mk' (-c) L.range) :
    Nat.card {G // L G - c = z} = Nat.card L.ker := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_neg_eq_add] at hz
  obtain ⟨G, hG⟩ := hz
  let e : {g // L g - c = z} ≃ {g // L g = L G} :=
    Equiv.subtypeEquivRight fun g => by rw [hG, sub_eq_iff_eq_add]
  exact Nat.card_congr (e.trans (L.toAddMonoidHom.fiberEquivKer G))

end Translation

/-- A constant polynomial is represented by a form taking value one at the
evaluation vectors. This identifies the shift in the uniformity theorem. -/
theorem symmetric_subtract_constants {v : X → V} (E : Fin S → Finset X)
    (hd : 1 ≤ d) (hcard : ∀ i, (E i).card = d - 1)
    (one : Dual K V) (hone : ∀ y, one (v y) = 1) (γ : Fin S → K)
    (G : Dual K (symPiece K V d)) (i : Fin S) (y : X) :
    (symSpecialize K v E hd hcard G - fun j => γ j • one) i (v y) =
      G (symInsert K v (E i) (show (E i).card + 1 = d by rw [hcard]; omega) (v y)) - γ i := by
  rw [Pi.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, hone, smul_eq_mul, mul_one]
  rfl

/-- Lemma 11, with any fixed shift c and the slightly stronger field bound
q ≥ d - 1. Equal fibre cardinalities give uniformity on the affine image. -/
theorem symmetric_uniform [DecidableEq X] [Fintype K] [FiniteDimensional K V]
    {v : X → V} {E : Fin S → Finset X} (hd : 1 ≤ d)
    (hinj : Function.Injective E) (hcard : ∀ i, (E i).card = d - 1)
    (hq : d - 1 ≤ Fintype.card K) (hli : EdgeIndependent K v E) (c : Fin S → Dual K V) :
    let L := symSpecialize K v E hd hcard
    ∃ A : AffineSubspace K (Fin S → Dual K V),
      Set.range (fun G => L G - c) = (A : Set (Fin S → Dual K V)) ∧
      finrank K ((Fin S → Dual K V) ⧸ A.direction) ≤ S * (edgeUnion E).card ∧
      ∀ z ∈ A, Nat.card {G // L G - c = z} = Fintype.card K ^ finrank K L.ker := by
  intro L
  refine ⟨AffineSubspace.mk' (-c) L.range, shifted_image L c, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk']
    exact symmetric_codim hd hinj hcard hq hli
  · intro z hz
    rw [shifted_fiber L c z hz, Module.natCard_eq_pow_finrank (K := K),
      Nat.card_eq_fintype_card]


/-- In the notation V = H*, the affine image lives in H^S itself. The displayed
evaluation identity includes the prescribed colour constants γᵢ. -/
theorem symmetric_polynomial_uniform {H : Type*} [AddCommGroup H] [Module K H]
    [DecidableEq X] [Fintype K] [FiniteDimensional K H]
    {v : X → Dual K H} {E : Fin S → Finset X} (hd : 1 ≤ d)
    (hinj : Function.Injective E) (hcard : ∀ i, (E i).card = d - 1)
    (hq : d - 1 ≤ Fintype.card K) (hli : EdgeIndependent K v E)
    (one : H) (hone : ∀ y, v y one = 1) (γ : Fin S → K) :
    let L := symSpecialize K v E hd hcard
    let Φ := fun G i => (Module.evalEquiv K H).symm (L G i) - γ i • one
    (∀ G i y, v y (Φ G i) =
      G (symInsert K v (E i) (show (E i).card + 1 = d by rw [hcard]; omega) (v y)) - γ i) ∧
    ∃ A : AffineSubspace K (Fin S → H),
      Set.range Φ = (A : Set (Fin S → H)) ∧
      finrank K ((Fin S → H) ⧸ A.direction) ≤ S * (edgeUnion E).card ∧
      ∀ z ∈ A, Nat.card {G // Φ G = z} = Fintype.card K ^ finrank K L.ker := by
  intro L Φ
  constructor
  · intro G i y
    dsimp only [Φ]
    rw [map_sub, Module.apply_evalEquiv_symm_apply, map_smul, hone, smul_eq_mul, mul_one]
    rfl
  let e : (Fin S → Dual K (Dual K H)) ≃ₗ[K] (Fin S → H) :=
    LinearEquiv.piCongrRight fun _ => (Module.evalEquiv K H).symm
  let L' := e.toLinearMap.comp L
  let c := fun i => γ i • one
  refine ⟨AffineSubspace.mk' (-c) L'.range, shifted_image L' c, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk']
    let r := Submodule.Quotient.equiv L.range L'.range e
      (LinearMap.range_comp L e.toLinearMap).symm
    rw [← r.finrank_eq]
    exact symmetric_codim hd hinj hcard hq hli
  · intro z hz
    have hk : L'.ker = L.ker := by
      ext G
      simp [L']
    change Nat.card {G // L' G - c = z} = _
    rw [shifted_fiber L' c z hz, hk, Module.natCard_eq_pow_finrank (K := K),
      Nat.card_eq_fintype_card]


/-- Uniform specialization costs a factor of at most q^m for any event in
the output space. The probability comparison is cleared of denominators. -/
theorem shifted_event_count {Y Z : Type*} [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] [Fintype K] [FiniteDimensional K Y] [FiniteDimensional K Z]
    (L : Y →ₗ[K] Z) (c : Z) (B : Set Z) {m : ℕ} (hm : finrank K (Z ⧸ L.range) ≤ m) :
    Nat.card {G // L G - c ∈ B} * Nat.card Z ≤
      Fintype.card K ^ m * Nat.card B * Nat.card Y := by
  classical
  let : Finite Y := Module.finite_of_finite K
  let : Finite Z := Module.finite_of_finite K
  let a : {G // L G - c ∈ B} → B × L.ker := fun x =>
    (⟨L x.1 - c, x.2⟩, ⟨x.1 - Function.invFun L (L x.1), by
      rw [LinearMap.mem_ker, map_sub, Function.apply_invFun_apply (f := L), sub_self]⟩)
  have ha : Function.Injective a := by
    intro x y h
    have h₁ : L x.1 - c = L y.1 - c := congrArg (fun p => p.1.val) h
    have h₂ : x.1 - Function.invFun L (L x.1) = y.1 - Function.invFun L (L y.1) :=
      congrArg (fun p => p.2.val) h
    rw [sub_left_inj.mp h₁] at h₂
    exact Subtype.ext (sub_left_inj.mp h₂)
  have hc := Nat.card_le_card_of_injective a ha
  rw [Nat.card_prod] at hc
  have he : Nat.card L.ker * Nat.card Z ≤ Fintype.card K ^ m * Nat.card Y := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L.ker),
      Module.natCard_eq_pow_finrank (K := K) (V := Z),
      Module.natCard_eq_pow_finrank (K := K) (V := Y),
      Nat.card_eq_fintype_card, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right Fintype.card_pos
    have h₁ := L.finrank_range_add_finrank_ker
    have h₂ := L.range.finrank_quotient_add_finrank
    omega
  calc
    _ ≤ Nat.card B * Nat.card L.ker * Nat.card Z := Nat.mul_le_mul_right _ hc
    _ = Nat.card B * (Nat.card L.ker * Nat.card Z) := mul_assoc ..
    _ ≤ Nat.card B * (Fintype.card K ^ m * Nat.card Y) := Nat.mul_le_mul_left _ he
    _ = _ := by ring

/-- The precise q^(Sσ) comparison used in the ambient union bound. -/
theorem symmetric_event_count [DecidableEq X] [Fintype K] [FiniteDimensional K V]
    {v : X → V} {E : Fin S → Finset X} (hd : 1 ≤ d)
    (hinj : Function.Injective E) (hcard : ∀ i, (E i).card = d - 1)
    (hq : d - 1 ≤ Fintype.card K) (hli : EdgeIndependent K v E)
    (c : Fin S → Dual K V) (B : Set (Fin S → Dual K V)) :
    Nat.card {G // symSpecialize K v E hd hcard G - c ∈ B} * Nat.card (Fin S → Dual K V) ≤
      Fintype.card K ^ (S * (edgeUnion E).card) * Nat.card B * Nat.card (Dual K (symPiece K V d)) :=
  shifted_event_count _ c B (symmetric_codim hd hinj hcard hq hli)

end
end Thresholds
