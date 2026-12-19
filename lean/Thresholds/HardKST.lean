import Thresholds.HardDefs
import Thresholds.KST

/-! Kővári–Sós–Turán applied to the union of the colour classes. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Hard

variable {N k n s t : ℕ}

theorem witness_small (h : Off.witness k n s t N) :
    ∃ G : Fin k → SimpleGraph (Fin N),
      (∀ i, (completeBipartiteGraph (Fin s) (Fin t)).Free (G i)) ∧
      ∀ I : Finset (Fin N), stable (⨆ i, G i) I → I.card < n := by
  obtain ⟨G, hG, h⟩ := h
  refine ⟨G, hG, fun I hI => ?_⟩
  by_contra! hn
  apply h ((Fin.castLEEmb hn).trans (I.orderEmbOfFin rfl).toEmbedding)
  intro i x y hxy
  exact hI _ (I.orderEmbOfFin_mem rfl (Fin.castLE hn x))
    _ (I.orderEmbOfFin_mem rfl (Fin.castLE hn y)) (SimpleGraph.iSup_adj.mpr ⟨i, hxy⟩)

private theorem volume_union_le (G : Fin k → SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    volume (⨆ i, G i) U ≤ ∑ i, volume (G i) U := by
  unfold volume
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  have h : neigh (⨆ i, G i) U x ⊆ Finset.univ.biUnion (fun i => neigh (G i) U x) := by
    intro y hy
    obtain ⟨hy, ha⟩ := (mem_neigh _).mp hy
    obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp ha
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (mem_neigh _).mpr ⟨hy, hi⟩⟩
  exact_mod_cast (Finset.card_le_card h).trans Finset.card_biUnion_le

private theorem volume_matrix (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    ∃ e : Fin U.card ↪ Fin N,
      volume G U = (Sided.ones (fun x y => G.Adj (e x) (e y)) : ℝ) := by
  let e := (U.orderEmbOfFin rfl).toEmbedding
  have he (x) : e x ∈ U := U.orderEmbOfFin_mem rfl x
  have hs (y) (hy : y ∈ U) : ∃ x, e x = y := by
    change y ∈ Set.range (U.orderEmbOfFin rfl)
    rwa [Finset.range_orderEmbOfFin]
  refine ⟨e, ?_⟩
  rw [volume, Sided.ones, Nat.cast_sum]
  symm
  refine Finset.sum_bij (fun x _ => e x) (fun x _ => he x)
    (fun _ _ _ _ h => e.injective h) ?_ ?_
  · intro y hy
    obtain ⟨x, rfl⟩ := hs y hy
    exact ⟨x, Finset.mem_univ _, rfl⟩
  · intro x _
    apply congrArg Nat.cast
    rw [← Set.ncard_coe_finset (neigh G U (e x))]
    refine Set.ncard_congr (fun y _ => e y) (fun y hy => (mem_neigh _).mpr ⟨he y, hy⟩)
      (fun _ _ _ _ h => e.injective h) ?_
    intro z hz
    obtain ⟨hz, ha⟩ := (mem_neigh _).mp hz
    obtain ⟨y, rfl⟩ := hs z hz
    exact ⟨y, ha, rfl⟩

private theorem volume_kst (hs : 1 ≤ s) (G : SimpleGraph (Fin N))
    (hG : (completeBipartiteGraph (Fin s) (Fin t)).Free G) (U : Finset (Fin N)) :
    volume G U ≤ (((t-1 : ℕ) : ℝ)^(1/(s : ℝ)) + ((s-1 : ℕ) : ℝ)) *
      (U.card : ℝ)^(1-1/(s : ℝ)) * U.card := by
  obtain ⟨e, he⟩ := volume_matrix G U
  have hf : Sided.avoids (fun x y => G.Adj (e x) (e y)) s t := by
    intro r c
    exact (Colour.free_iff G s t).mpr hG (r.trans e) (c.trans e)
  rw [he]
  refine (Sided.kst hs hf).trans ?_
  rcases U.card.eq_zero_or_pos with h | h
  · simp [h]
  have hp : 0 ≤ 1 - 1/(s : ℝ) :=
    sub_nonneg.mpr (div_le_self zero_le_one (Nat.one_le_cast.mpr hs))
  have hpow := Real.one_le_rpow (Nat.one_le_cast.mpr h) hp
  rw [add_mul, add_mul]
  refine add_le_add (le_of_eq (mul_right_comm _ _ _)) ?_
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hpow) (by positivity)

theorem union_sparse (hs : 2 ≤ s) (k t : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N : ℕ} (G : Fin k → SimpleGraph (Fin N)),
      (∀ i, (completeBipartiteGraph (Fin s) (Fin t)).Free (G i)) →
      ∀ U : Finset (Fin N),
        volume (⨆ i, G i) U ≤ C * (U.card : ℝ)^((1 : ℝ)-1/(s : ℝ)) * U.card := by
  let A := ((t-1 : ℕ) : ℝ)^(1/(s : ℝ)) + ((s-1 : ℕ) : ℝ)
  refine ⟨1 + k*A, le_add_of_nonneg_right (by unfold A; positivity), ?_⟩
  intro N G hG U
  refine (volume_union_le G U).trans ?_
  have hsum := Finset.sum_le_card_nsmul Finset.univ (fun i => volume (G i) U)
    (A * (U.card : ℝ)^(1-1/(s : ℝ)) * U.card)
    (fun i _ => volume_kst (by omega : 1 ≤ s) (G i) (hG i) U)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_assoc] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
    (by positivity))

end Thresholds.Hard
