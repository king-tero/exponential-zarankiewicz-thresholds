import Thresholds.WindowDefs

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Window

def light (a s : ℕ) : ℝ := (a:ℝ)*2^(a-1) + 2*a*s

def steep (a s : ℕ) (L : ℝ) : ℝ :=
  (a:ℝ)*2^(a-1)*s + 2*s*L*a*L^(s-1) + (2*s*L)^s

variable {a s : ℕ} {N t w d L : ℝ}

theorem budget (hs : 1 ≤ s) (ha : 2 ≤ a) (hL : 1 ≤ L) (hn : 0 < N)
    (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < d) (h1 : 1 ≤ N*w^a)
    (h2 : 1 ≤ d*(N*w)) (h3 : w ≤ d*(N*w^a)) (h4 : 1 ≤ d*N)
    (ht : 0 ≤ t) (ht' : t ≤ N*w^s) :
    (a:ℝ)*(2*N*w)^(a-1)*(N*(N*w/L+s)) + a*(N/L)^(a-1)*(2*s*N) +
      2*(s:ℝ)*L*a*(N*w*L^(s-1))*N^(a-1) + (2*(s:ℝ)*L)^s*t^a ≤
        (light a s/L + steep a s L*d)*(N*w^a)*N^a := by
  have hL0 := zero_lt_one.trans_le hL
  have hr : (N/L)^(a-1) ≤ N^(a-1)/L * (N*w^a) := by
    rw [div_pow]
    exact (div_le_div_of_nonneg_left (by positivity) hL0 (le_self_pow₀ hL (by omega))).trans
      (le_mul_of_one_le_right (by positivity) h1)
  have hx : t^a ≤ (N*w)^a * (d*N) := by
    have htN := ht'.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one hw.le hu (by omega)) hn.le)
    rw [mul_comm _ (d*N), ← one_mul (t^a)]
    exact mul_le_mul h4 (pow_le_pow_left₀ ht htN a) (pow_nonneg ht a) (mul_nonneg hd.le hn.le)
  calc
    _ ≤ (a:ℝ)*(2*N*w)^(a-1)*(N*(N*w/L+s*(d*(N*w)))) +
          a*(N^(a-1)/L*(N*w^a))*(2*s*N) +
          2*(s:ℝ)*L*a*(N*(d*(N*w^a))*L^(s-1))*N^(a-1) +
          (2*(s:ℝ)*L)^s*((N*w)^a*(d*N)) := by
      have hsq := le_mul_of_one_le_right (Nat.cast_nonneg s : (0 : ℝ) ≤ _) h2
      gcongr
    _ = _ := by
      unfold light steep
      have hp (z : ℝ) : z^a = z^(a-1)*z := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [mul_pow, mul_pow, mul_pow N w a, hp w, hp N]
      ring

end Thresholds.Window
