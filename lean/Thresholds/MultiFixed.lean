import Thresholds.MultiAsymptotic

/-! Leading upper bound when the forbidden pattern is fixed. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Multi
open Real Filter

variable {r a t : ℕ} {u s : Fin r → ℕ} {ε : ℝ}

def interior : ∀ {r : ℕ}, (Fin r → ℕ) → (Fin r → ℕ) → ℕ → Prop
  | 0, _, _, _ => True
  | _+1, u, s, a => (u 0 = s 0 ∨ penalty (tail u) (tail s) a < s 0) ∧
      interior (tail u) (tail s) a

theorem interior_of_match (hu : ∀ i, u i ≤ s i) (ha : ∀ i, a < s i) : interior u s a := by
  induction r with
  | zero => trivial
  | succ r ih =>
    have ha' : ∀ i, a < tail s i := fun i => ha i.succ
    have hu' : ∀ i, tail u i ≤ tail s i := fun i => hu i.succ
    refine ⟨Or.inr ?_,ih hu' ha'⟩
    have hp : 0 < ∏ i, tail s i := Finset.prod_pos (fun i _ => Nat.zero_lt_of_lt (ha' i))
    have h := (Nat.mul_le_mul_right a (Finset.prod_le_prod (s := Finset.univ)
      (fun _ _ => hu' _))).trans_lt (Nat.mul_lt_mul_of_pos_left (ha 0) hp)
    rw [penalty,product, div_lt_iff₀ (by positivity), mul_comm (s 0:ℝ)]
    exact_mod_cast h

theorem interior.room {y : ℝ} (h : interior u s a) (hs : ∀ i, 0 < s i)
    (hy : 0 < y) (R : ℝ) : ∀ᶠ n : ℕ in atTop, room u s a n y R := by
  induction r with
  | zero => exact Eventually.of_forall (fun _ => trivial)
  | succ r ih =>
    have hi := ih h.2 (fun i => hs i.succ)
    rcases h.1 with he | hp
    · filter_upwards [hi] with n hn
      exact ⟨Or.inl he,hn⟩
    have hs' : (0:ℝ) < s 0 := Nat.cast_pos.mpr (hs 0)
    have hex : 0 < 1 - penalty (tail u) (tail s) a/(s 0) :=
      sub_pos.mpr ((div_lt_iff₀ hs').mpr (by rwa [one_mul]))
    have hl := ((tendsto_rpow_atTop hex).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity : 0 < y^(penalty (tail u) (tail s) a/(s 0)))
    filter_upwards [hi, hl.eventually (eventually_ge_atTop R)] with n hn hR
    exact ⟨Or.inr hR,hn⟩


theorem fixed_factorial (hs : ∀ i, 0 < s i) (hu : ∀ i, u i ≤ s i)
    (ha : 0 < a) (ht : a < t) (h : interior u s a) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : App.Host n, ¬ App.containsCone H (Partite.complete s) t →
      (images u a H:ℝ) ≤ (1+ε)/aut u a *
        (((t-1).descFactorial a:ℕ):ℝ)^penalty u s 1 * (n:ℝ)^exponent u s a := by
  let B := (((t-1).descFactorial a:ℕ):ℝ)
  have hb : 0 < B := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  let y := B^(1/(a:ℝ))
  have hy : 0 < y := by unfold y; positivity
  have hy' : B = y^a := by
    rw [show y = B^(1/(a:ℝ)) by rfl, ← rpow_mul_natCast hb.le,
      one_div_mul_cancel (by positivity : (a:ℝ) ≠ 0),rpow_one]
  have hp : y^penalty u s a = B^penalty u s 1 := by
    unfold y
    rw [← rpow_mul hb.le]
    congr 1
    rw [penalty,penalty,product,product,mul_one,Nat.cast_mul]
    rw [← mul_div_assoc,← mul_assoc, mul_comm (1/(a:ℝ)),mul_assoc,one_div_mul_cancel
      (by positivity : (a:ℝ) ≠ 0),mul_one]
  obtain ⟨R,_,hr⟩ := sharp_count u s a hs hu he
  filter_upwards [h.room hs hy R,eventually_gt_atTop 0] with n hn hpos
  intro H hf
  have him : (images u a H:ℝ) * aut u a = (count (box u a) H:ℝ) := by
    rw [images,aut,← Nat.cast_mul,App.copies_mul,labelled_count]
  have hc := hr hpos (by omega : 0 < t) hy hy'.le hn H ((zero_iff _ _ _).mpr hf)
  rw [hp] at hc
  rw [← mul_le_mul_iff_left₀ (aut_pos u a),him,mul_right_comm _ _ (aut u a),
    mul_right_comm _ _ (aut u a), div_mul_cancel₀ _ (aut_pos u a).ne']
  exact hc

end Thresholds.Multi

