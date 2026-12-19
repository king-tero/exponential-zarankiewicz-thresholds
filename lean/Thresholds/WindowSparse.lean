import Thresholds.WindowSmallCost
import Thresholds.WindowLargeCost
import Thresholds.WindowExcess
import Thresholds.WindowLowCount
import Thresholds.WindowTruncate

/-! The contribution of tuples containing at least one low column. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Window

open Finset
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] {A : X → Y → Prop}
  {a b s n t : ℕ} {w R L δ : ℝ}

def charges (a s : ℕ) (N w L t : ℝ) : ℝ :=
  (a:ℝ)*(2*N*w)^(a-1)*(N*(N*w/L+s)) + a*(N/L)^(a-1)*(2*s*N) +
    2*(s:ℝ)*L*a*(N*w*L^(s-1))*N^(a-1) + (2*(s:ℝ)*L)^s*t^a

theorem charged (ha : 1 ≤ a) (hs : 2 ≤ s) (hn : 0 < n) (hL : 0 < L) (hw : 0 < w)
    (hX : Fintype.card X ≤ n) (hY : Fintype.card Y = n)
    (ht : (t:ℝ) ≤ n*w^s) (h : sparse A s t) :
    let V := high A n s w L
    ∑ g : Fin a ↪ Y, ((low A V g:ℝ)-pure A V s g) ≤ charges a s n w L t := by
  let U := large A n w L
  let V := high A n s w L
  have hs' : 1 ≤ s := by omega
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (low_difference ha hs' h U V)
  rw [Nat.cast_sum, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at hc
  simp_rw [Nat.cast_sub (pure_le ha A V s _)] at hc
  exact hc.trans (add_le_add (add_le_add (small_cost ha hs' hn hL hw hY ht h)
    (large_cost ha hs hn hL hw hX hY ht h)) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (large_card hs' hn hL hw hY ht h) s) (by positivity)))


theorem low_moment (hX : Fintype.card X ≤ n)
    (ht : (t:ℝ) ≤ n*w^s) (h : sparse A s t) (V : Set Y) (a : ℕ) :
    ∑ g : Fin a ↪ Y, ((low A V g).descFactorial s:ℝ) ≤ ((n:ℝ)*w^a)^s*(n:ℝ)^a := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (low_sum h V a)
  rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at hc
  have hxs : (Fintype.card X:ℝ)^s ≤ (n:ℝ)^s := by exact_mod_cast Nat.pow_le_pow_left hX s
  refine hc.trans ((mul_le_mul hxs
    (pow_le_pow_left₀ (by positivity) ht a) (by positivity) (by positivity)).trans_eq ?_)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm s a]
  ring

theorem low_bound (hb : 1 ≤ b) (hs : b < s) (ha : s < a) (hn : 0 < n)
    (hR : 2*(s:ℝ) ≤ R) (hL : 0 < L) (hw : 0 < w) (hZ : 1 ≤ (n:ℝ)*w^a)
    (hX : Fintype.card X ≤ n) (hY : Fintype.card Y = n)
    (ht : (t:ℝ) ≤ n*w^s) (h : sparse A s t)
    (hδ : charges a s n w L t ≤ δ*((n:ℝ)*w^a)*(n:ℝ)^a) :
    let V := high A n s w L
    ∑ g : Fin a ↪ Y, ((low A V g).descFactorial b:ℝ) ≤
      ((s-1).descFactorial b:ℝ)*(Vᶜ.ncard:ℝ)^a +
        ((b:ℝ)*R^(b-1)*δ+(2/R)^(s-b))*((n:ℝ)*w^a)^b*(n:ℝ)^a := by
  let V := high A n s w L
  have ha' : 1 ≤ a := by omega
  have h' := charged ha' (by omega : 2 ≤ s) hn hL hw hX hY ht h
  have hm := truncated_sum hb hs hR hZ (pure_le ha' A V s)
    (h'.trans hδ) (low_moment hX ht h V a)
  exact hm.trans (add_le_add (by exact_mod_cast pure_sum hb A V a s) le_rfl)

end Thresholds.Window

