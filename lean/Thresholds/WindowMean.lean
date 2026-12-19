import Thresholds.WindowSizes
import Thresholds.WindowScale
import Thresholds.WindowPower

/-! A uniform estimate for all powers of normalized row degrees in a dense column set. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Window

open Real Finset

variable {X Y : Type*} [Fintype X] [Fintype Y] {A : X → Y → Prop}
  {s t n : ℕ} {L w z q : ℝ}

def loss (s : ℕ) (L q : ℝ) : ℝ :=
  q*(L^(s-1))^(q-1)*s*L^s

theorem normalized_mean (hs : 2 ≤ s) (hn : 0 < n) (hL : 0 < L) (hw : 0 < w)
    (hz : 0 < z) (hX : Fintype.card X ≤ n) (ht : (t:ℝ) ≤ z*w^s)
    (h : sparse A s t) (hr : ∀ y, (n:ℝ)*w/L+s ≤ rows A y)
    (hq : 1 ≤ q) :
    ∑ x, ((cols A x:ℝ)/(z*w))^q ≤
      (n:ℝ)*(((Fintype.card Y:ℝ)/z)^(1-1/(s:ℝ)))^q + loss s L q/w := by
  let M : ℝ := ((Fintype.card Y:ℝ)/z)^(1-1/(s:ℝ))
  have hs' : 1 ≤ s := by omega
  have hM : 0 ≤ M := by unfold M; positivity
  have hY := card_bound hs' hn hL hw hz hX ht h hr
  have hD (x : X) : (cols A x:ℝ)/(z*w) ≤ L^(s-1) :=
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact cols_bound hs hn hL hw hz hX ht h hr x)
  have hsums (U : Finset X) : ∑ x ∈ U, (cols A x:ℝ)/(z*w) ≤
      U.card*M+(s:ℝ)*L^s/w := by
    rw [← sum_div]
    apply (div_le_iff₀ (by positivity)).mpr
    refine (sum_bound hs' h U).trans ?_
    have hN := scaled_mean hs' hz hw (Nat.cast_nonneg (Fintype.card Y)) ht
    calc
      _ ≤ (U.card:ℝ)*(z*w*M) + (s:ℝ)*(z*L^s) := by
        rw [mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left hN (by positivity))
          (mul_le_mul_of_nonneg_left hY (by positivity))
      _ = _ := by field_simp
  refine (power_sum hq hM (by positivity) (fun x => by positivity) hD hsums).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hX)
    (Real.rpow_nonneg hM q)) (le_of_eq (by unfold loss; ring))

end Thresholds.Window

