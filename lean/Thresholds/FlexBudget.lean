import Thresholds.FlexDefs

/-! The extra rows in the flexible construction fit the prescribed-edge budget. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.App

open Real

/-- A linear lower bound for w² converts the square-root estimate into
a row cost, with F available for the excess above four blocks of S rows. -/
private theorem row_cost {d S w T F : ℕ} (hs : 0 < S) (hS : 800*d ≤ S)
    (hT : 50*T ≤ S^3 + 100*F)
    (hw : 3 * (w : ℝ) ≤ 80 * √((T : ℝ)/(2*S))) :
    w*(d-1)*S ≤ 4*(d-1)*S^2 + F := by
  have hw' : 9*w^2*S ≤ 3200*T := by
    have h := pow_le_pow_left₀ (by positivity) hw 2
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), ← mul_div_assoc,
      le_div_iff₀ (by positivity)] at h
    exact_mod_cast (show 9*(w : ℝ)^2*S ≤ 3200*T by linarith only [h])
  have hsq : 4*w*S ≤ w^2 + 4*S^2 := by
    exact_mod_cast (show 4*(w : ℝ)*S ≤ (w : ℝ)^2 + 4*(S : ℝ)^2 by
      linarith only [sq_nonneg ((w : ℝ)-2*S)])
  have hlin : 36*S^2*w ≤ 144*S^3 + 6400*F := by
    linarith only [Nat.mul_le_mul_right S hsq, hw', hT, Nat.zero_le (S^3)]
  apply le_of_mul_le_mul_left _ (show 0 < 36*S by omega)
  have hc := Nat.mul_le_mul_right F (show 6400*(d-1) ≤ 36*S by omega)
  linarith only [Nat.mul_le_mul_right (d-1) hlin, hc]

theorem flex_room {d S E : ℕ} (hd : 2 ≤ d) (hS : 800*d ≤ S)
    (hw : 3 * (flexRows S (adjusted d S E) : ℝ) ≤ 80 * √((adjusted d S E : ℝ)/(2*S))) :
    E + Colour.budget d S (2*S + lowerCuts S + flexRows S (adjusted d S E)) + 3 ≤
      adjusted d S E := by
  let F := if 100*E ≤ S^3 then 0 else E
  have he : adjusted d S E = mainTarget d S + E + F := by
    unfold adjusted F
    split <;> omega
  have hf : 100*E ≤ S^3 + 100*F := by
    unfold F
    split <;> omega
  have hT : 50*adjusted d S E ≤ S^3 + 100*F := by
    rw [he, mainTarget]
    have hb := Nat.mul_le_mul_right (S^2) (show 100*(8*d-4) ≤ S by omega)
    linarith only [hb, hf]
  have hr := row_cost (by omega) hS hT hw
  have hl : lowerCuts S ≤ S :=
    Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) (by norm_num))
  have hl' := Nat.mul_le_mul_right S (Nat.mul_le_mul_right (d-1) hl)
  have hs : S+3 ≤ 4*S^2 := by nlinarith
  rw [Colour.budget]
  conv_rhs => rw [he, mainTarget, show 8*d-4 = 8*(d-1)+4 by omega]
  linarith only [hr, hl', hs]

end Thresholds.App
