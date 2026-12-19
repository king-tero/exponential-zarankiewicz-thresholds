import Thresholds.MultiInduction
import Thresholds.MultiSharpMoment

/-! Normalizing the falling factorial moments, with a variable last scale. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Multi
open Real Filter Topology

variable {s b v n : ℕ} {p y δ ε : ℝ}

def scale (s : ℕ) (p : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  y^(p/s) * (n:ℝ)^(1-p/s)

theorem scale_pos (hn : 0 < n) (hy : 0 < y) : 0 < scale s p n y := by
  unfold scale
  positivity

theorem scale_pow (hn : 0 < n) (hy : 0 < y) (s : ℕ) (p : ℝ) (b v : ℕ) :
    (n:ℝ)^v * (scale s p n y)^b =
      y^(p*b/s) * (n:ℝ)^((v:ℝ)+b-p*b/s) := by
  rw [scale,mul_pow, ← rpow_mul_natCast hy.le, ← rpow_mul_natCast (by positivity),
    show p / (s:ℝ) * b = p*b/s by ring, mul_left_comm, ← rpow_natCast,
    ← rpow_add (by positivity : (0:ℝ)<n)]
  congr 2
  ring

theorem step_slack (b : ℕ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ (1+2*δ)^b ≤ 1+ε := by
  let f (x : ℝ) := (1+2*x)^b
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  have h0 : f 0 < 1+ε := by simpa [f] using he
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (hpos.and (((ge_mem_nhds he).and (hf.eventually (ge_mem_nhds h0))).filter_mono
    nhdsWithin_le_nhds)).exists

theorem step_moment {X : Type} [Fintype X] (hs : 0 < s) (hb : b ≤ s)
    (hn : 0 < n) (hy : 0 < y) (hδ : 0 < δ) (hle : δ ≤ ε) (he : (1+2*δ)^b ≤ 1+ε)
    (hr : b = s ∨ (s:ℝ)/δ ≤ scale s p n y) (hc : Fintype.card X ≤ n^v) (f : X → ℕ)
    (hf : ((∑ x, (f x).descFactorial s : ℕ) : ℝ) ≤
      (1+δ)*y^p*(n:ℝ)^((v:ℝ)-p+s)) :
    ((∑ x, (f x).descFactorial b : ℕ) : ℝ) ≤
      (1+ε)*y^(p*b/s)*(n:ℝ)^((v:ℝ)+b-p*b/s) := by
  have hs' : (0:ℝ) < s := by positivity
  rw [show (v:ℝ)-p+s = (v:ℝ)+s-p by ring] at hf
  rcases hr with rfl | hr
  · rw [mul_div_cancel_right₀ _ hs'.ne']
    exact hf.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))
  let z := scale s p n y
  have hz : 0 < z := scale_pos hn hy
  have hle' : (s:ℝ) ≤ z*δ := (div_le_iff₀ hδ).mp hr
  have hbound : ((∑ x, (f x).descFactorial s : ℕ) : ℝ) ≤
      ((n^v:ℕ):ℝ)*((1+δ)*z)^s := by
    refine hf.trans ?_
    rw [Nat.cast_pow,mul_pow,mul_left_comm,show z = scale s p n y by rfl,scale_pow hn hy,
      mul_div_cancel_right₀ _ hs'.ne',← mul_assoc]
    gcongr
    exact le_self_pow₀ (by linarith) hs.ne'
  have hh := sharp_moment hs hb (by positivity) hc f hbound
  refine hh.trans ?_
  rw [Nat.cast_pow, mul_assoc (1+ε), ← scale_pow hn hy]
  calc
    _ ≤ (n:ℝ)^v * ((1+2*δ)*z)^b := by gcongr; linarith
    _ ≤ _ := by
      rw [mul_pow,mul_left_comm]
      exact mul_le_mul_of_nonneg_right he (by positivity)

end Thresholds.Multi

