import Thresholds.FlagData
import Thresholds.FlagLinear
import Thresholds.FlagSupport

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Flag

open Module

section
variable {K : Type*} [Field K] {l c δ : ℕ}

/-- Either the slice exhausts the compressed product or its dimension uses the full
budget left by the support. The floor in the latter case costs at most one. -/
private theorem record_delta {H₀ n z : ℕ} (hl : 4 ≤ l) (hc : 2 * c ≤ l) (hδ : δ + c ≤ l)
    (hprod : δ ≤ n + H₀ + (2 * compressionSize l - 1))
    (hslice : min (l / 2 - min H₀ (l / 2)) n ≤ z + (l - 2 * c)) :
    (δ : ℝ) ≤ (min H₀ (l / 2) : ℕ) + (z : ℝ) + 3 * ((l : ℝ) / 2 - c) +
      (4 * Real.sqrt l + 1) := by
  have hnat : 2 * δ + 6 * c ≤ 2 * min H₀ (l / 2) + 2 * z + 3 * l +
      4 * compressionSize l + 2 := by omega
  have hreal : 2 * (δ : ℝ) + 6 * c ≤ 2 * (min H₀ (l / 2) : ℕ) + 2 * (z : ℝ) +
      3 * l + 4 * compressionSize l + 2 := by exact_mod_cast hnat
  linarith only [hreal, compression_size_le (l := l) (by omega)]

private theorem record_codim {u a b : ℕ}
    (ha : u - a ≤ 2 * compressionSize l - 1)
    (hb : a - b ≤ 2 * compressionSize l - 1) :
    u + 2 ≤ b + 4 * compressionSize l := by
  have hp : 0 < compressionSize l := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  omega

private theorem slice_intersection {a : Fin l → K} (ha : ∀ i, a i ≠ 0)
    {S V : Space K l} (hS : S ≤ orth a V) (hV : V ≤ orth a V) :
    finrank K S ≤ finrank K (S ⊓ V : Space K l) + (l - 2 * finrank K V) := by
  have hd := orth_dim ha V
  have he := Submodule.finrank_sup_add_finrank_inf_eq S V
  have hle := Submodule.finrank_mono (sup_le hS hV)
  omega

private def rankIndex (W : Space K l) : Fin (l + 1) :=
  ⟨finrank K W, Nat.lt_succ_of_le (by simpa only [finrank_pi, Fintype.card_fin] using W.finrank_le)⟩

private def recordParams (H₀ : ℕ) (U M B : Space K l) : Params l :=
  ⟨⟨min H₀ (l / 2), by omega⟩, rankIndex M, rankIndex (U ⊓ M),
    rankIndex B, rankIndex (B ⊓ M)⟩

private theorem record_valid {U V M B : Space K l} {H₀ : ℕ}
    (hU : U ≤ V) (hM : M ≤ V) (hB : B ≤ U)
    (hz : finrank K M ≤ l / 2 - min H₀ (l / 2))
    (hδ : (δ : ℝ) ≤ (min H₀ (l / 2) : ℕ) + (finrank K M : ℝ) +
      3 * ((l : ℝ) / 2 - finrank K V) + (4 * Real.sqrt l + 1))
    (hsize : 2 * finrank K B + H₀ ≤ l)
    (hν : finrank K U + 2 ≤ finrank K B + 4 * compressionSize l) :
    Valid (recordParams H₀ U M B) (finrank K U) (finrank K V) δ := by
  refine ⟨min_le_right _ _, Submodule.finrank_mono inf_le_left,
    Submodule.finrank_mono inf_le_right, ?_, hz, hδ,
    Submodule.finrank_mono (inf_le_inf_right M hB), ?_, ?_, hν⟩
  · have he := Submodule.finrank_sup_add_finrank_inf_eq U M
    have hle := Submodule.finrank_mono (sup_le hU hM)
    simp only [recordParams, rankIndex]
    omega
  · have h1 := Submodule.finrank_sup_add_finrank_inf_eq U M
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq B M
    have hle := Submodule.finrank_mono (sup_le_sup_right hB M)
    simp only [recordParams, rankIndex]
    omega
  · exact (Nat.add_le_add_left (min_le_left H₀ (l / 2)) _).trans hsize

private theorem compressed_rank [Fintype K] (hq : l < Fintype.card K)
    {A Z Z₁ N : Space K l} (hmul : A * Z₁ ≤ N)
    (hloss : finrank K Z - finrank K Z₁ ≤ 2 * compressionSize l - 1) :
    finrank K Z ≤ finrank K N + holes A + (2 * compressionSize l - 1) := by
  have hs := hole_product hq A Z₁
  have hm := Submodule.finrank_mono hmul
  omega

end

variable {K : Type*} [Field K] [Fintype K] {l k c δ : ℕ}

/-- The two compressed products, the full-support vector, and the intersection data
give a record for every flag. The slice rule depends only on the first product and H. -/
theorem flag_record (hl : 4 ≤ l) (hq : l < Fintype.card K)
    {a : Fin l → K} (ha : ∀ i, a i ≠ 0) (L : Finset (Space K l))
    (hL : ∀ U V : Space K l, ∃ N ∈ L, N ≤ U * V ∧
      ∃ U₀ V₀ : Space K l, U₀ ≤ U ∧ V₀ ≤ V ∧ U₀ * V₀ ≤ N ∧
        finrank K U - finrank K U₀ ≤ 2 * compressionSize l - 1 ∧
        finrank K V - finrank K V₀ ≤ 2 * compressionSize l - 1 ∧ (U = V → U₀ = V₀))
    {U V : Space K l} (hf : (U, V) ∈ flags a k c δ) :
    ∃ p : Params l, Valid p k c δ ∧ ∃ N₁ ∈ L, ∃ N₀ ∈ L,
      ∃ u : Fin l → K, ∃ M B : Space K l,
        M ≤ slice N₁ (cap p) ∧ finrank K M = p.z.val ∧
        finrank K (slice N₁ (cap p)) ≤ p.z.val + (l - 2 * c) ∧
        2 * finrank K (envelope a N₀ u) + p.H.val ≤ l ∧
        B ≤ envelope a N₀ u ∧ finrank K B = p.k'.val ∧
        finrank K (B ⊓ M : Space K l) = p.j'.val ∧ B ≤ U ∧
        finrank K (U ⊔ M : Space K l) + p.j.val = k + p.z.val ∧ M ≤ V := by
  change IsFlag a U V ∧ finrank K U = k ∧ finrank K V = c ∧
    finrank K (orth a (U * V)) = δ at hf
  obtain ⟨hf, rfl, rfl, rfl⟩ := hf
  obtain ⟨_, _, hc, _, hδ⟩ := flag_dims ha hf (by omega)
  obtain ⟨N₁, hN₁L, hN₁, A, Z₁, hA, _, hAZ, hAloss, hZloss, _⟩ :=
    hL U (orth a (U * V))
  obtain ⟨N₀, hN₀L, hN₀, B, B', hB, _, hBB, hBloss, _, heq⟩ := hL A A
  rw [← heq rfl] at hBB
  obtain ⟨u, hBE, hE⟩ := support_record hq ha hA hB hf.2.2.2 hBB hN₀
  let n := l / 2 - min (holes A) (l / 2)
  let S := slice N₁ n
  let M : Space K l := S ⊓ V
  have hS : S ≤ orth a V := (slice_le N₁ n).trans (hN₁.trans (product_orth a U V))
  have hcut := slice_intersection ha hS hf.2.2.1
  have hz : finrank K M ≤ n := (Submodule.finrank_mono (show M ≤ S from inf_le_left)).trans
    ((slice_dim N₁ n).le.trans (min_le_left _ _))
  have hvalid : Valid (recordParams (holes A) U M B)
      (finrank K U) (finrank K V) (finrank K (orth a (U * V))) := by
    refine record_valid hf.2.1 (show M ≤ V from inf_le_right) (hB.trans hA) hz ?_ ?_
      (record_codim hAloss hBloss)
    · apply record_delta hl hc hδ (compressed_rank hq hAZ hZloss)
      rw [← slice_dim]
      exact hcut
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Submodule.finrank_mono hBE)) _).trans hE
  exact ⟨recordParams (holes A) U M B, hvalid, N₁, hN₁L, N₀, hN₀L, u, M, B,
    inf_le_left, rfl, hcut, (Nat.add_le_add_left (min_le_left _ _) _).trans hE,
    hBE, rfl, rfl, hB.trans hA, Submodule.finrank_sup_add_finrank_inf_eq U M, inf_le_right⟩

end Thresholds.Flag
end
