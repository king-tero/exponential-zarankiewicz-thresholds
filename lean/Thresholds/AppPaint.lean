import Thresholds.Applications
import Thresholds.ColourSym
import Thresholds.Choices

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App
open Module Thresholds.Colour Thresholds.Clean Thresholds.Geo

variable {K X H : Type*} [Field K] [Fintype K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H] {n v d : ℕ}

/-- Retain only successes outside the exceptional set, then maximize their count. -/
theorem many_events {Ω I : Type*} [Finite Ω] [Nonempty Ω] [Fintype I]
    (D : I → Set Ω) (B : Set Ω) {p r : ℝ} (hr : r < 1) (hB : prob B ≤ r)
    (hD : ∀ i, p ≤ prob (D i)) :
    ∃ g, g ∉ B ∧ (Fintype.card I : ℝ) * (p-r) ≤ ({i | g ∈ D i}.ncard : ℝ) := by
  classical
  let _ := Fintype.ofFinite Ω
  let count (g : Ω) := {i | g ∈ D i}.ncard
  obtain ⟨g, hg, hmax⟩ := Set.exists_max_image Bᶜ count (Set.toFinite _)
    (exists_outside (hB.trans_lt hr))
  refine ⟨g, hg, ?_⟩
  have hprob (i : I) : p - r ≤ prob (D i \ B) := by
    have h := prob_split (Set.subset_sdiff_union (D i) B)
    exact sub_le_iff_le_add.mpr ((hD i).trans (h.trans (add_le_add le_rfl hB)))
  have hcount (x : Ω) : ∑ i, mark (D i \ B) x ≤ (count g : ℝ) := by
    by_cases hx : x ∈ B
    · simp [mark, hx]
    · have he (i : I) : mark (D i \ B) x = mark {i | x ∈ D i} i := by simp [mark, hx]
      simp_rw [he, sum_mark]
      exact Nat.cast_le.mpr (hmax x hx)
  calc
    _ = ∑ _ : I, (p - r) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ i, prob (D i \ B) := Finset.sum_le_sum fun i _ => hprob i
    _ ≤ (count g : ℝ) := by
      simp_rw [prob, ← sum_mark]
      rw [← Finset.sum_div, Finset.sum_comm,
        div_le_iff₀ (by exact_mod_cast Nat.card_pos (α := Ω) : (0 : ℝ) < Nat.card Ω)]
      refine (Finset.sum_le_sum (s := Finset.univ) fun x _ => hcount x).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

theorem kernel_lower {V I : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype I] (F : V →ₗ[K] (I → K)) :
    (Fintype.card K : ℝ) ^ (-(Fintype.card I : ℝ)) ≤ prob (F.ker : Set V) := by
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast (Fintype.one_lt_card (α := K)).le
  have hr : finrank K F.range ≤ Fintype.card I := by
    simpa only [finrank_pi] using F.range.finrank_le
  refine (Real.rpow_le_rpow_of_exponent_le hq
    (neg_le_neg (Nat.cast_le.mpr hr))).trans_eq ?_
  rw [prob, ← Nat.card_coe_set_eq]
  change _ = (Nat.card F.ker : ℝ) / Nat.card V
  rw [Module.natCard_eq_pow_finrank (K := K) (V := F.ker),
    Module.natCard_eq_pow_finrank (K := K) (V := V), Nat.card_eq_fintype_card,
    Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_sub (zero_lt_one.trans_le hq), ← F.finrank_range_add_finrank_ker, Nat.cast_add]
  congr 1
  ring

/-- Non-d-sets contribute a zero coordinate to the linear system. -/
private theorem paint_lower {I : Type*} [Fintype I] (Y : X → Dual K H) (E : I → Finset X) :
    (Fintype.card K : ℝ) ^ (-(Fintype.card I : ℝ)) ≤
      prob {G : Paint K H d | ∀ i, paint Y G (E i) = 0} := by
  let F : Paint K H d →ₗ[K] (I → K) :=
    { toFun := fun G i => paint Y G (E i)
      map_add' := by
        intro G G'
        ext i
        simp only [Pi.add_apply, paint]
        split <;> simp
      map_smul' := by
        intro c G
        ext i
        simp only [Pi.smul_apply, paint]
        split <;> simp }
  have he : {G : Paint K H d | ∀ i, paint Y G (E i) = 0} = (F.ker : Set _) := by
    ext G
    exact (funext_iff.symm : _ ↔ F G = 0).trans LinearMap.mem_ker.symm
  rw [he]
  exact kernel_lower F

/-- Some good colouring retains at least the expected injection count after
charging the full cost of every exceptional colouring. -/
theorem many_injections (Y : X → Dual K H) (a : Fin n ↪ X)
    (J : Finset (Finset (Fin v))) (B : Set (Paint K H d)) {r : ℝ}
    (hr : r < 1) (hB : prob B ≤ r) :
    ∃ G : Paint K H d, G ∉ B ∧
      (n.descFactorial v : ℝ) * ((Fintype.card K : ℝ)^(-(J.card : ℝ)) - r) ≤
        (injections J (fun e => paint Y G (e.map a) = 0) : ℝ) := by
  let _ : Finite (Paint K H d) := Module.finite_of_finite K
  let D (f : Fin v ↪ Fin n) :=
    {G : Paint K H d | ∀ e ∈ J, paint Y G ((e.map f).map a) = 0}
  have hD (f : Fin v ↪ Fin n) : (Fintype.card K : ℝ)^(-(J.card : ℝ)) ≤ prob (D f) := by
    simpa only [Fintype.card_coe, Subtype.forall, D] using
      paint_lower (d := d) Y (fun e : J => (e.val.map f).map a)
  have h := many_events D B hr hB hD
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin] at h
  exact h

end Thresholds.App
