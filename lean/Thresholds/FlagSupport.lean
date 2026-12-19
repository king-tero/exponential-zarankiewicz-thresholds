import Thresholds.FlagLinear

/-! The support estimates of Lemma 9. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Thresholds.Flag

open Module LinearMap

variable {K : Type*} [Field K] {l : ℕ}

private def zeroCoords (W : Space K l) : Set (Fin l) := {i | ∀ x ∈ W, x i = 0}

/-- Number of coordinates at which every vector in W vanishes. -/
def holes (W : Space K l) : ℕ := Nat.card (zeroCoords W)

private def holeSpace (W : Space K l) : Space K l where
  carrier := {x | ∀ i, i ∉ zeroCoords W → x i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by intro x y hx hy i hi; simp [hx i hi, hy i hi]
  smul_mem' := by intro c x hx i hi; simp [hx i hi]

private theorem hole_dim (W : Space K l) : finrank K (holeSpace W) = holes W := by
  classical
  let e : holeSpace W ≃ₗ[K] (zeroCoords W → K) :=
    { toFun := fun x i ↦ x.val i.val
      invFun := fun y ↦ ⟨fun i ↦ if h : i ∈ zeroCoords W then y ⟨i, h⟩ else 0,
        by intro i hi; simp [hi]⟩
      left_inv := by
        intro x
        ext i
        by_cases h : i ∈ zeroCoords W
        · simp [h]
        · simp [h, x.property i h]
      right_inv := by intro y; ext i; simp [i.property]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  rw [e.finrank_eq, finrank_pi, holes, Nat.card_eq_fintype_card]

/-- All coordinates active somewhere in W can be made nonzero simultaneously. -/
private theorem full_support [Fintype K] (hq : l < Fintype.card K) (W : Space K l) :
    ∃ u ∈ W, ∀ i, i ∉ zeroCoords W → u i ≠ 0 := by
  classical
  let I := {i : Fin l // i ∉ zeroCoords W}
  let f (i : I) : Dual K W := (LinearMap.proj i.val).comp W.subtype
  have hne (i : I) : f i ≠ 0 := by
    intro he
    exact i.property (fun x hx ↦ LinearMap.congr_fun he ⟨x, hx⟩)
  have hcount (i : I) : Fintype.card (ker (f i)) * Fintype.card K ≤ 1 * Fintype.card W := by
    rw [one_mul, Module.card_eq_pow_finrank (K := K) (V := ker (f i)),
      Module.card_eq_pow_finrank (K := K) (V := W),
      ← Dual.finrank_ker_add_one_of_ne_zero (hne i), pow_succ]
  have hsmall : Fintype.card I * 1 < Fintype.card K := by
    rw [mul_one]
    apply (Fintype.card_subtype_le _).trans_lt
    rwa [Fintype.card_fin]
  obtain ⟨u, hu⟩ := compression_union (fun i : I ↦ fun x : W ↦ x ∈ ker (f i)) hcount hsmall
  exact ⟨u.val, u.property, fun i hi ↦ hu ⟨i, hi⟩⟩

theorem hole_product [Fintype K] (hq : l < Fintype.card K) (U V : Space K l) :
    finrank K V ≤ finrank K (U * V) + holes U := by
  obtain ⟨u, hu, hfull⟩ := full_support hq U
  let T := (LinearMap.mulLeft K u).comp V.subtype
  have hr : range T ≤ U * V := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.mul_mem_mul hu x.property
  have hk : (ker T).map V.subtype ≤ holeSpace U := by
    rintro _ ⟨x, hx, rfl⟩ i hi
    exact (mul_eq_zero.mp (congrFun (mem_ker.mp hx) i)).resolve_left (hfull i hi)
  have h := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq, hole_dim] at h
  rw [← T.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (Submodule.finrank_mono hr) h

/-- The fixed space for the second compressed factor in the support count. -/
def envelope (a : Fin l → K) (N : Space K l) (u : Fin l → K) : Space K l where
  carrier := {x | (∀ i, u i = 0 → x i = 0) ∧ u * x ∈ N ∧ x ∈ orth a N}
  zero_mem' := ⟨by intro i _; rfl, by simp, (orth a N).zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx, hNx, hox⟩ ⟨hy, hNy, hoy⟩
    exact ⟨fun i hi ↦ by simp [hx i hi, hy i hi], mul_add u x y ▸ N.add_mem hNx hNy,
      (orth a N).add_mem hox hoy⟩
  smul_mem' := by
    rintro c x ⟨hx, hNx, hox⟩
    exact ⟨fun i hi ↦ by simp [hx i hi], by simpa using N.smul_mem c hNx,
      (orth a N).smul_mem c hox⟩

private theorem hole_orth (a : Fin l → K) {A N : Space K l} (hN : N ≤ A * A) :
    holeSpace A ≤ orth a N := by
  intro x hx
  apply mem_orth.mpr
  intro y hy
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ zeroCoords A
  · let f : Dual K (Fin l → K) := LinearMap.proj i
    have hz : A * A ≤ ker f := by
      apply Submodule.mul_le.mpr
      intro v hv w _
      change v i * w i = 0
      rw [hi v hv, zero_mul]
    have hy₀ : y i = 0 := hz (hN hy)
    rw [hy₀, mul_zero]
  · rw [hx i hi, mul_zero, zero_mul]

/-- Multiplication by u embeds the envelope in N. Its sum with the unused
coordinate space embeds in the orthogonal of N, and that sum is direct. -/
private theorem envelope_dim {a : Fin l → K} (ha : ∀ i, a i ≠ 0)
    {A N : Space K l} {u : Fin l → K} (hu : u ∈ A) (hN : N ≤ A * A) :
    2 * finrank K (envelope a N u) + holes A ≤ l := by
  let W := envelope a N u
  let T := (LinearMap.mulLeft K u).comp W.subtype
  have hr : range T ≤ N := by
    rintro _ ⟨x, rfl⟩
    exact x.property.2.1
  have hk : ker T = ⊥ := by
    apply ker_eq_bot'.mpr
    intro x hx
    ext i
    exact (mul_eq_zero.mp (congrFun hx i)).elim (x.property.1 i) id
  have hdim := T.finrank_range_add_finrank_ker
  rw [hk, finrank_bot, add_zero] at hdim
  have hd : Disjoint W (holeSpace A) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    funext i
    by_cases hi : i ∈ zeroCoords A
    · exact hx.1 i (hi _ hu)
    · exact hy i hi
  have hs : W ⊔ holeSpace A ≤ orth a N := sup_le (fun _ hx ↦ hx.2.2) (hole_orth a hN)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (holeSpace A)
  rw [hd.eq_bot, finrank_bot, add_zero, hole_dim] at hsup
  have h₁ := Submodule.finrank_mono hr
  have h₂ := Submodule.finrank_mono hs
  have h₃ := orth_dim ha N
  change 2 * finrank K W + holes A ≤ l
  omega

/-- The second compression yields one vector and a fixed space containing B
whose dimension already accounts for the missing coordinates of A. -/
theorem support_record [Fintype K] (hq : l < Fintype.card K) {a : Fin l → K}
    (ha : ∀ i, a i ≠ 0) {U A B N : Space K l} (hA : A ≤ U) (hB : B ≤ A)
    (hc : U * U ≤ orth a U) (hN₁ : B * B ≤ N) (hN₂ : N ≤ A * A) :
    ∃ u : Fin l → K, B ≤ envelope a N u ∧ 2 * finrank K (envelope a N u) + holes A ≤ l := by
  obtain ⟨u, hu, hfull⟩ := full_support hq B
  refine ⟨u, ?_, envelope_dim ha (hB hu) hN₂⟩
  intro x hx
  refine ⟨?_, hN₁ (Submodule.mul_mem_mul hu hx), mem_orth.mpr ?_⟩
  · intro i hi
    have hz : i ∈ zeroCoords B := by_contra fun h ↦ hfull i h hi
    exact hz x hx
  · intro y hy
    have hAA : A * A ≤ U * U :=
      Submodule.mul_le.mpr (fun _ hv _ hw ↦ Submodule.mul_mem_mul (hA hv) (hA hw))
    have h := (mem_orth.mp (hc (hAA (hN₂ hy)))) x (hA (hB hx))
    simpa [dot, mul_comm, mul_left_comm, mul_assoc] using h

end Thresholds.Flag
end
