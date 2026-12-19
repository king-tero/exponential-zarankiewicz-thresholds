import Thresholds.WindowDense
import Thresholds.WindowSparse
import Thresholds.WindowUnit
import Thresholds.WindowBudget
import Thresholds.WindowConvex
import Thresholds.WindowLimits

/-! A single estimate for the two competing sources of labelled bicliques. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Window
open Filter Real

variable {a b s n : ℕ} {ε : ℝ}

def ratio (s a n t : ℕ) : ℝ :=
  (t:ℝ)/(n:ℝ)^(1-(s:ℝ)/a)

def scale (s a n t : ℕ) : ℝ :=
  max 1 ((ratio s a n t)^((a:ℝ)/s))

def main (s b a n t : ℕ) : ℝ :=
  max ((s-1).descFactorial b:ℝ) ((ratio s a n t)^((a:ℝ)*b/s))

private theorem join_errors {B N T E F K L ε : ℝ}
    (hB : 0 ≤ B) (hN : 0 ≤ N) (he : E+F ≤ ε) :
    B*N*(T+E)+(K*L+F*B*N) ≤ B*N*(T+ε)+K*L := by
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hB hN)]

theorem split_sharp (hb : 1 ≤ b) (hs : b < s) (ha : s < a) (he : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, t ≤ n →
      ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ (t:ℝ) ≤ n*w^s ∧ (n:ℝ)*w^a = scale s a n t ∧
      ∀ {X Y : Type} [Fintype X] [Fintype Y] {A : X → Y → Prop},
        Fintype.card X ≤ n → Fintype.card Y = n → sparse A s t →
        let V := high A n s w L
        (count A b a:ℝ) ≤ (scale s a n t)^b*(n:ℝ)^a *
            (((V.ncard:ℝ)/n)^((a:ℝ)*((s:ℝ)-b)/s)+ε) +
              ((s-1).descFactorial b:ℝ)*(Vᶜ.ncard:ℝ)^a := by
  classical
  have ha' : 2 ≤ a := by omega
  have hs' : 1 ≤ s := by omega
  have hC : 0 ≤ light a s := by unfold light; positivity
  obtain ⟨R,L,hR,hL,htune⟩ := tune hb hs he hC
  have hL' : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨E,hE,hD⟩ := dense_bound hs ha hL'
  obtain ⟨η,hη,hη'⟩ := htune (steep a s L) E (by unfold steep; positivity) hE
  refine ⟨L,hL,?_⟩
  filter_upwards [unit_small (by omega : 1 ≤ a) hη, eventually_gt_atTop 0] with n hδ hn
  intro t htn
  obtain ⟨d,w,hd,hdn,hdw,hu,ht,hZ⟩ := weight hs' ha hn htn
  have hw := hd.trans_le hdw
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨h1,h2,h3,h4⟩ := unit_bounds ha' hn' hd hdn hdw hu
  refine ⟨w,hw,hu,ht,hZ,?_⟩
  intro X Y _ _ A hX hY h
  let V := high A n s w L
  have hB := budget hs' ha' hL hn' hw hu hd h1 h2 h3 h4 (Nat.cast_nonneg t) ht
  have hl := low_bound hb hs ha hn hR hL' hw h1 hX hY ht h hB
  have hh := hD hn hw hn' hX ht (part_sparse h V) (fun y => y.property)
  have hscale : (n:ℝ)^b*((n:ℝ)*w^b)^a = ((n:ℝ)*w^a)^b*(n:ℝ)^a := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a b]
    ring
  rw [Set.fintypeCard_eq_ncard V, hscale] at hh
  have he' : E/((n:ℝ)*w) ≤ E*d := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_assoc]
    exact le_mul_of_one_le_right hE h2
  have herr := (add_le_add_left he' _).trans (hη' d hd (hδ d hd hdn))
  dsimp only
  rw [split_count hb A V a, Nat.cast_add, Nat.cast_sum, show scale s a n t = _ from hZ.symm]
  exact (add_le_add hh hl).trans (join_errors (by positivity) (by positivity) herr)


theorem upper (hb : 1 ≤ b) (hs : b < s) (ha : s < a) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, t ≤ n →
      ∀ {X Y : Type} [Fintype X] [Fintype Y] {A : X → Y → Prop},
        Fintype.card X ≤ n → Fintype.card Y = n → sparse A s t →
        (count A b a:ℝ) ≤ (1+ε)*main s b a n t*(n:ℝ)^a := by
  obtain ⟨L,_,hL⟩ := split_sharp hb hs ha he
  filter_upwards [hL,eventually_gt_atTop 0] with n hn hn'
  intro t ht X Y _ _ A hX hY h
  obtain ⟨w,_,_,_,_,hc⟩ := hn t ht
  let V := high A n s w L
  have hv : (Vᶜ.ncard:ℝ)+V.ncard = n := by
    have hvc := Set.ncard_compl_add_ncard V
    rw [Nat.card_eq_fintype_card, hY] at hvc
    exact_mod_cast hvc
  have hr : 0 ≤ ratio s a n t := by unfold ratio; positivity
  have hz : 0 ≤ scale s a n t := zero_le_one.trans (le_max_left _ _)
  have hk : 0 ≤ ((s-1).descFactorial b:ℝ) := by positivity
  have hsum := convex_total (b:=b) (by omega : 1 ≤ a) (scale_ge ha hs) hk hz
    (Nat.cast_nonneg Vᶜ.ncard) (Nat.cast_nonneg V.ncard) (Nat.cast_pos.mpr hn') hv he.le
      (show ε+0 ≤ ε by simp)
  rw [zero_mul,zero_mul,add_zero,normalize (by omega) hs hr
    (show scale s a n t = max 1 ((ratio s a n t)^((a:ℝ)/s)) from rfl)] at hsum
  exact (hc hX hY h).trans hsum

end Thresholds.Window

