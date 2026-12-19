import Thresholds.Ambient
import Thresholds.Counting
import Thresholds.Scale
import Thresholds.Terminal

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds

open Real Finset

def degreeProduct (T w : ℕ) : ℕ := ∏ i ∈ Icc 1 w, terminalDegree T i

theorem degree_log {T w : ℕ} (hT : 4 ≤ T) (hw : scaleV T ≤ w) :
    logb 2 (degreeProduct T w) ≤ 2 * (w : ℝ) + 3 * scaleV T + 2 * logb 2 T := by
  rw [degreeProduct, Nat.cast_prod, logb_prod]
  · exact terminal_log_sum hT (scaleV_fourth T) hw
  · intro i hi
    have := (terminalDegree_spec T (mem_Icc.mp hi).1).1
    exact_mod_cast (show terminalDegree T i ≠ 0 by omega)

/-- The sided product, including the ceiling in T, for arbitrary real a ≥ 1. -/
def sidedWidth (a : ℝ) (S : ℕ) : ℕ :=
  let T := ⌈2 * a * (S : ℝ)^2⌉₊
  let w := scaleU S T + scaleV T
  2 ^ (S + w) * degreeProduct T w

theorem sided_width_bound {S : ℕ} {a : ℝ} (hS : 2 ≤ S) (ha : 1 ≤ a) :
    (sidedWidth a S : ℝ) ≤ 2 ^ ((S : ℝ) + 40 * √(a * S)) := by
  let T := ⌈2 * a * (S : ℝ)^2⌉₊
  have hT : 4 ≤ T := by
    have hs : (2 : ℝ) ≤ S := by exact_mod_cast hS
    have h : (4 : ℝ) ≤ 2 * a * (S : ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (S : ℝ))]
    have hh : (4 : ℝ) ≤ T := h.trans (Nat.le_ceil _)
    exact_mod_cast hh
  unfold sidedWidth
  dsimp only
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact sided_scale hS ha rfl rfl (degree_log hT (Nat.le_add_left _ _))

def mainTarget (d S : ℕ) := (8 * d - 4) * S ^ 2
def extensionRows (d S : ℕ) :=
  2 * scaleU S (mainTarget d S) + scaleV (mainTarget d S)

theorem target_lower {d S : ℕ} (hd : 2 ≤ d) : 12 * S ^ 2 ≤ mainTarget d S :=
  Nat.mul_le_mul_right _ (by omega)

theorem extension_lower {d S : ℕ} (hd : 2 ≤ d) (hS : 0 < S) :
    21 * √(S : ℝ) ≤ extensionRows d S := by
  unfold extensionRows
  push_cast
  exact ordinary_w_ge hS (target_lower hd)

/-- Total after inserting Sections 5 and 7 parameters, including the partite variant.
The summand starts from the exponent of the flag-count bound. -/
theorem construction_count_bound {q d S K : ℕ} (hp : q.Prime) (hq : 2 * S < q)
    (hd : 2 ≤ d) (hS : 32 ≤ S) (hK : K ≤ S) :
    normalisedCount q S K (extensionRows d S) ≤ 35 * (q : ℝ) ^ (-(113 / 100 : ℝ)) :=
  count_uniform hS hK (extension_lower hd (by omega)) hp.isPrimePow hq

/-- Region (4) and the auxiliary cone condition budget. -/
theorem construction_sizes {d S K : ℕ} (hd : 2 ≤ d) (hS : 32 ≤ S) (hK : K ≤ S) :
    let P := lowerCuts K
    let R := cubicRows K
    let M := 2 * S + P
    let B := M - R
    P ≤ R ∧ S ≤ B - P ∧ 2 * M ^ 2 ≤ mainTarget d S ∧ 2 * P ≤ B - P ∧ M ≤ 3 * S := by
  intro P R M B
  have hpr : P ≤ R := Nat.ceil_mono (by linarith [Nat.cast_nonneg (α := ℝ) K] :
    (K : ℝ) / 16 ≤ (K : ℝ) / 4)
  have hk : (K : ℝ) ≤ S := by exact_mod_cast hK
  have hs : (32 : ℝ) ≤ S := by exact_mod_cast hS
  have hpr' : (P : ℝ) < (K : ℝ) / 16 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrr : (R : ℝ) < (K : ℝ) / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hp : 10 * P ≤ S := by
    exact_mod_cast (show 10 * (P : ℝ) ≤ S by linarith)
  have hr : R ≤ S := by exact_mod_cast (show (R : ℝ) ≤ S by linarith)
  have hm : 10 * M ≤ 21 * S := by unfold M; omega
  have hh := Nat.pow_le_pow_left hm 2
  have hmass : 2 * M^2 ≤ 12 * S^2 := by nlinarith
  unfold B M
  exact ⟨hpr, by omega, hmass.trans (target_lower hd), by omega, by omega⟩

def ordinaryProduct (S : ℕ) : ℝ :=
  let w := extensionRows 2 S
  let P := lowerCuts S
  let R := cubicRows S
  (2 : ℝ) ^ (2 * S + P + w) * (3 / 2) ^ R * (5 / 6) ^ P * degreeProduct (12 * S ^ 2) w

def ordinaryWidth (S : ℕ) : ℕ :=
  if S < 32 then (8 * S ^ 2) ^ S else ⌊ordinaryProduct S⌋₊

theorem ordinary_product_bound {S : ℕ} (hS : 32 ≤ S) :
    ordinaryProduct S ≤ graphScaleBase ^ S * 2 ^ (84 * √(S : ℝ)) := by
  have hT : 4 ≤ 12 * S ^ 2 := by nlinarith
  have hv : scaleV (12 * S ^ 2) ≤ extensionRows 2 S := Nat.le_add_left _ _
  exact ordinary_scale hS rfl rfl rfl rfl rfl (degree_log hT hv)

theorem ordinary_width_bound {S : ℕ} (hS : 2 ≤ S) :
    (ordinaryWidth S : ℝ) ≤ graphScaleBase ^ S * 2 ^ (84 * √(S : ℝ)) := by
  unfold ordinaryWidth
  split
  · rename_i h
    exact_mod_cast ordinary_fallback_scale hS h
  · exact (Nat.floor_le (by unfold ordinaryProduct; dsimp only; positivity)).trans
      (ordinary_product_bound (by omega))

/-- Section 6 after inserting the full terminal product. No hypothesis on its size
or on the size of the ambient space is left to discharge. -/
theorem construction_union {q : ℝ} {S K d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hS : 32 ≤ S) (hK : K ≤ S) (hw : extensionRows d S ≤ 4 * S) :
    let T := mainTarget d S
    let w := extensionRows d S
    let b := 2 * S + lowerCuts K + w
    q ^ (b * (d - 1) * S + S + (d - 1) * S ^ 2) *
      (q ^ (-(2 * (T : ℝ))) + b * 4 ^ b * (degreeProduct T w : ℝ) * q ^ (-(T : ℝ))) ≤
      q ^ (-((S : ℝ)^2) - 2) := by
  intro T w b
  have h := (construction_sizes hd hS hK).2.2.2.2
  have hb : b ≤ 7 * S := by unfold b w; omega
  have ht : 4 ≤ T := (show 4 ≤ 12 * S ^ 2 by nlinarith).trans (target_lower hd)
  have hv : scaleV T ≤ w := Nat.le_add_left _ _
  have hroot : 2 * √(6 * (T : ℝ) / S) ≤ ↑w := by
    have hu : √(6 * (T : ℝ) / S) ≤ scaleU S T := Nat.le_ceil _
    change _ ≤ ((2 * scaleU S T + scaleV T : ℕ) : ℝ)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (scaleV T)]
  exact ambient_union hq hS hd hb hw hv rfl (ambient_time_cube (by omega) hroot hw)
    (terminal_product_bound ht (scaleV_fourth T) hv)

end Thresholds
end
