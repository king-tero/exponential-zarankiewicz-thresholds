import Thresholds.BezoutDim
import Thresholds.BezoutLower
import Thresholds.BezoutSeries
import Mathlib.Tactic.Ring

/-! A normalized Hilbert series. A cut costs at most d(1-x), while
a component of codimension at most a contributes at least (1-x)^a. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Bezout
open MvPolynomial

variable {K σ : Type*} [Field K] [Fintype σ] {I J s : Ideal (MvPolynomial σ K)}
    {S : Finset (Ideal (MvPolynomial σ K))} {x : ℝ}

def mass (I : Ideal (MvPolynomial σ K)) (x : ℝ) : ℝ :=
  (1 - x) ^ (Fintype.card σ + 1) * series (H I) x

theorem mass_nonneg (I : Ideal (MvPolynomial σ K)) (hx : 0 < x) (h1 : x < 1) :
    0 ≤ mass I x :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr h1.le) _) (series_nonneg _ hx)

theorem H_le (I : Ideal (MvPolynomial σ K)) (t : ℕ) :
    H I t ≤ (t + Fintype.card σ).choose (Fintype.card σ) :=
  (rank_le I t).trans_eq (count_piece K σ t)

theorem H_bounded (I : Ideal (MvPolynomial σ K)) : bounded (H I) :=
  ⟨Fintype.card σ, H_le I⟩

theorem mass_le (I : Ideal (MvPolynomial σ K)) (hx : 0 < x) (h1 : x < 1) :
    mass I x ≤ 1 :=
  series_upper hx h1 (H_le I)

theorem mass_min [IsAlgClosed K] {a : ℕ} (hg : generated I a)
    (hs : s ∈ I.minimalPrimes) (hx : 0 < x) (h1 : x < 1) :
    (1 - x) ^ a ≤ mass s x := by
  obtain ⟨c, hc⟩ := min_coords hg hs
  have h := series_lower hx h1 (H_bounded _) (lower_piece hc)
  have hn := sub_nonneg.mpr h1.le
  let n := Fintype.card σ
  calc
    (1 - x)^a ≤ (1 - x)^(n - (n - a)) :=
      pow_le_pow_of_le_one hn (sub_le_self _ hx.le) (by omega)
    _ ≤ (1 - x)^(n - (n - a)) * ((1-x)^(n - a + 1) * series (H s) x) :=
      le_mul_of_one_le_right (pow_nonneg hn _) h
    _ = mass s x := by
      rw [← mul_assoc, ← pow_add, show n - (n - a) + (n - a + 1) = n + 1 by omega]
      rfl


theorem mass_erase [DecidableEq (Ideal (MvPolynomial σ K))]
    (hS : (S : Set _) ⊆ J.minimalPrimes) (hs : s ∈ S) (h : s ∈ I.minimalPrimes) :
    ∃ e : ℕ, ∀ x : ℝ, 0 < x → x < 1 →
      x ^ e * (mass (core I (S.erase s)) x + mass s x) ≤ mass (core I S) x := by
  obtain ⟨hrest, hle, b, hb, hbs⟩ := separator hS hs h
  refine ⟨b.totalDegree, fun x hx h1 => ?_⟩
  have hker (f : MvPolynomial σ K) (hf : b * f ∈ core I S) : f ∈ s :=
    (h.1.1.mem_or_mem (hle hf)).resolve_left hbs
  have hi := series_split (d := b.totalDegree) hx h1 (H_bounded _) (H_bounded _)
    (H_bounded _) fun t => (add_le_add
      (rank_mono _ (Nat.le_add_right t b.totalDegree)) le_rfl).trans
        (rank_step hrest hb le_rfl hker t)
  unfold mass
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi (pow_nonneg (sub_nonneg.mpr h1.le) _)


theorem mass_cut {g : MvPolynomial σ K} {d : ℕ} (hd : g.totalDegree ≤ d)
    (hav : ∀ p ∈ relevant I S, g ∉ p) (hx : 0 < x) (h1 : x < 1) :
    mass (core (I ⊔ Ideal.span {g}) S) x ≤ (d : ℝ) * (1 - x) * mass (core I S) x := by
  have hreg := core_regular hav
  have hin : core I S ≤ core (I ⊔ Ideal.span {g}) S := core_mono le_sup_left S
  have hg : g ∈ core (I ⊔ Ideal.span {g}) S :=
    le_core _ S (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton g)))
  have hm := series_cut hx h1 (H_bounded _) (H_bounded _) (rank_anti hin)
    (rank_step hin hg hd hreg)
  unfold mass
  rw [mul_left_comm ((d : ℝ) * (1 - x))]
  exact mul_le_mul_of_nonneg_left hm (pow_nonneg (sub_nonneg.mpr h1.le) _)

end Thresholds.Bezout

