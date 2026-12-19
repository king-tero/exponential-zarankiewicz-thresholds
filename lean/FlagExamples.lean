import Thresholds.FlagCount
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false
set_option warningAsError true

open Thresholds Thresholds.Flag Module

noncomputable section
namespace FlagExamples

/-! Nonempty classes of flags for both lengths, over a field of characteristic two. -/

variable {K : Type*} [Field K] {n : ℕ}

theorem product_span (U V : Space K n) :
    U * V = Submodule.span K {w | ∃ x ∈ U, ∃ y ∈ V, ∀ i, w i = x i * y i} := by
  rw [Submodule.mul_def]
  congr 1
  ext w
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, fun _ => rfl⟩
  · rintro ⟨x, hx, y, hy, hw⟩
    exact ⟨x, hx, y, hy, (funext hw).symm⟩

theorem odd_exponent : mainExponent (101 : ℕ) (2 : ℕ) (50 : ℕ) (50 : ℕ) =
    1052255 / 808 := by
  norm_num [mainExponent]

theorem cubic_iff (a : Fin n → K) (U : Space K n) :
    U * U ≤ orth a U ↔ ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U,
      ∑ i, a i * x i * y i * z i = 0 := by
  rw [Submodule.mul_le]
  simp only [mem_orth, dot, Pi.mul_apply, mul_assoc]

private def dup : (Fin n → K) →ₗ[K] (Fin (n + n) → K) where
  toFun x := Fin.append x x
  map_add' x y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Pi.add_apply, Fin.append_left, Fin.append_right]
  map_smul' c x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Pi.smul_apply, RingHom.id_apply, Fin.append_left, Fin.append_right]

theorem flags_positive [Fintype K] [CharP K 2] (hn : 0 < n) :
    0 < (flags (1 : Fin (n + n) → K) 1 n n).ncard := by
  let : Finite (Space K (n + n)) :=
    Finite.of_injective (fun W : Space K (n + n) => (W : Set (Fin (n + n) → K)))
      SetLike.coe_injective
  let : NeZero (n + n) := ⟨by omega⟩
  let V := (dup (K := K) (n := n)).range
  have hinj : Function.Injective (dup (K := K) (n := n)) := by
    intro x y hxy
    funext i
    have hi := congrFun hxy (Fin.castAdd n i)
    change Fin.append x x _ = Fin.append y y _ at hi
    simpa using hi
  have hVrank : finrank K V = n := by
    unfold V
    rw [LinearMap.finrank_range_of_inj hinj]
    simp
  have hUV : (1 : Space K (n + n)) ≤ V := by
    rw [Submodule.one_le]
    refine ⟨1, ?_⟩
    funext i
    change Fin.append (1 : Fin n → K) 1 i = 1
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Fin.append_left, Fin.append_right, Pi.one_apply]
  have hV : V ≤ orth 1 V := by
    rintro _ ⟨x, rfl⟩
    apply mem_orth.mpr
    rintro _ ⟨y, rfl⟩
    change dot (1 : Fin (n + n) → K) (Fin.append x x) (Fin.append y y) = 0
    rw [dot, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.one_apply, one_mul]
    exact CharTwo.add_self_eq_zero _
  have hδ := orth_dim (a := 1) (fun i => one_ne_zero) V
  rw [hVrank] at hδ
  refine (Set.ncard_pos (Set.toFinite _)).mpr ⟨(1,V), ⟨Submodule.one_le.mp le_rfl, hUV, hV, ?_⟩, ?_, hVrank, ?_⟩
  · change (1 : Space K (n + n)) * 1 ≤ orth 1 1
    rw [one_mul]
    exact hUV.trans (hV.trans (orth_anti 1 hUV))
  · change finrank K ↥(1 : Space K (n + n)) = 1
    rw [Submodule.one_eq_span, finrank_span_singleton one_ne_zero]
  · change finrank K (orth 1 (1 * V)) = n
    rw [one_mul]
    omega

local notation "GF" => GaloisField 2 15
local instance : Fintype GF := Fintype.ofFinite _

private theorem qsize : Fintype.card GF = 32768 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 15 (by decide)]
  decide

private theorem sqrt10000 : Real.sqrt 10000 = 100 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 10000 by norm_num), Real.sqrt_nonneg 10000]

private theorem nonzero_weight (i : Fin n) : (1 : Fin n → GF) i ≠ 0 := one_ne_zero

theorem short_check :
    0 < (flags (1 : Fin 4 → GF) 1 2 2).ncard ∧
      ((flags (1 : Fin 4 → GF) 1 2 2).ncard : ℝ) ≤ (32768 : ℝ) ^ (11 : ℝ) := by
  refine ⟨flags_positive (K := GF) (n := 2) (by decide), ?_⟩
  have h := flag_count (l := 4) (by decide) (by rw [qsize]; decide) nonzero_weight 1 2 2
  have he : mainExponent (4 : ℕ) (1 : ℕ) (2 : ℕ) (2 : ℕ) + circuitEta (4 : ℕ) = 11 := by
    norm_num [mainExponent, circuitEta]
  rw [he, qsize] at h
  exact_mod_cast h

theorem long_check :
    0 < (flags (1 : Fin 10000 → GF) 1 5000 5000).ncard ∧
      ((flags (1 : Fin 10000 → GF) 1 5000 5000).ncard : ℝ) ≤
        (32768 : ℝ) ^ (21547500 : ℝ) := by
  refine ⟨flags_positive (K := GF) (n := 5000) (by decide), ?_⟩
  have h := flag_long (l := 10000) (by decide) (by rw [qsize]; decide) nonzero_weight 1 5000 5000
  have he : mainExponent (10000 : ℕ) (1 : ℕ) (5000 : ℕ) (5000 : ℕ) +
      181 / 20 * (10000 : ℕ) * Real.sqrt (10000 : ℕ) = 21547500 := by
    norm_num [mainExponent, sqrt10000]
  rw [he, qsize] at h
  exact_mod_cast h

/-- info: 'FlagExamples.short_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms short_check
/-- info: 'FlagExamples.long_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms long_check

end FlagExamples
end
