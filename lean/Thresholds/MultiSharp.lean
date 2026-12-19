import Thresholds.MultiScale

/-! The leading coefficient in the complete multipartite upper bound.
A matched pair of equal sizes needs no lower bound on its scale. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Multi
open Real Filter Topology

variable {r a n t : ℕ} {u s : Fin r → ℕ} {y R : ℝ}

def room : ∀ {r : ℕ}, (Fin r → ℕ) → (Fin r → ℕ) → ℕ → ℕ → ℝ → ℝ → Prop
  | 0, _, _, _, _, _, _ => True
  | _+1, u, s, a, n, y, R =>
    (u 0 = s 0 ∨ R ≤ scale (s 0) (penalty (tail u) (tail s) a) n y) ∧
    room (tail u) (tail s) a n y R

theorem room_mono {Q : ℝ} (h : room u s a n y R) (hle : Q ≤ R) : room u s a n y Q := by
  induction r with
  | zero => trivial
  | succ r ih =>
    exact ⟨h.1.imp_right hle.trans,ih h.2⟩

theorem sharp_count (u s : Fin r → ℕ) (a : ℕ) (hs : ∀ i, 0 < s i)
    (hu : ∀ i, u i ≤ s i) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ {n t : ℕ} {y : ℝ}, 0 < n → 0 < t → 0 < y →
      (((t-1).descFactorial a:ℕ):ℝ) ≤ y^a → room u s a n y R →
      ∀ H : App.Host n, count (box s t) H = 0 →
        (count (box u a) H:ℝ) ≤
          (1+ε)*y^(penalty u s a)*(n:ℝ)^((volume u a:ℝ)-penalty u s a) := by
  induction r generalizing ε with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro n t y _ _ hy hbase _ H hz
    rw [single,Nat.descFactorial_eq_zero_iff_lt] at hz
    rw [single]
    simp only [volume,penalty,product,Finset.univ_eq_empty,Finset.sum_empty,Finset.prod_empty,
      Nat.zero_add,one_mul,Nat.cast_one,div_one,sub_self,rpow_zero,mul_one,rpow_natCast]
    refine le_trans ?_ (hbase.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
    exact_mod_cast Nat.descFactorial_le a (by omega : {x | H {x}}.ncard ≤ t-1)
  | succ r ih =>
    have hs' : ∀ i, 0 < tail s i := fun i => hs i.succ
    have hu' : ∀ i, tail u i ≤ tail s i := fun i => hu i.succ
    obtain ⟨δ,hd,hde,hδ⟩ := step_slack (u 0) he
    obtain ⟨Q,hQ,hq⟩ := ih (tail u) (tail s) hs' hu' hd
    refine ⟨max Q ((s 0:ℝ)/δ),lt_of_lt_of_le hQ (le_max_left _ _),?_⟩
    intro n t y hn ht hy hbase hroom H hz
    have hr := hroom.1.imp_right (le_max_right _ _).trans
    have hr' := room_mono hroom.2 (le_max_left _ _)
    rw [peel] at hz ⊢
    have hsum := link_bound hs' ht
      (C := (1+δ)*y^(penalty (tail u) (tail s) a)) (by positivity)
      (hq hn ht hy hbase hr') hn hz
    rw [degree_count] at hsum ⊢
    have hcard : Fintype.card (V (tail u) a ↪ Fin n) ≤ n^volume (tail u) a := by
      rw [Fintype.card_embedding_eq,Fintype.card_fin,← Nat.card_eq_fintype_card,vertices]
      exact Nat.descFactorial_le_pow _ _
    rw [penalty_step a (hs 0),volume_step,Nat.cast_add]
    exact step_moment (hs 0) (hu 0) hn hy hd hde hδ hr hcard _ hsum


/-- The growth test for t at scale n^γ. A step with equal part sizes
just transfers the same falling factorial from the common link. -/
def admissible : ∀ {r : ℕ}, (Fin r → ℕ) → (Fin r → ℕ) → ℕ → ℝ → Prop
  | 0, _, _, _, _ => True
  | _+1, u, s, a, γ =>
    u 0 ≤ s 0 ∧ (u 0 = s 0 ∨ (1-γ)*penalty (tail u) (tail s) a ≤ s 0) ∧
      admissible (tail u) (tail s) a γ

theorem admissible.le {γ : ℝ} (h : admissible u s a γ) : ∀ i, u i ≤ s i := by
  induction r with
  | zero => exact fun i => Fin.elim0 i
  | succ r ih =>
    intro i
    cases i using Fin.cases with
    | zero => exact h.1
    | succ i => exact ih h.2.2 i

theorem admissible_zero (hs : ∀ i, 0 < s i) (h : allowed u s a) : admissible u s a 0 := by
  induction r with
  | zero => trivial
  | succ r ih =>
    have hs' : ∀ i, 0 < tail s i := fun i => hs i.succ
    have hprod : 0 < ∏ i, tail s i := Finset.prod_pos (fun i _ => hs' i)
    refine ⟨h.1,Or.inr ?_,ih hs' h.2.2⟩
    rw [sub_zero,one_mul,penalty,div_le_iff₀ (by positivity)]
    exact_mod_cast h.2.1

private theorem scale_lower {p γ : ℝ} {s : ℕ} (hs : 0 < s) (hn : 0 < n)
    (hγ : 0 ≤ γ) (hp : 0 ≤ p) (hh : (1-γ)*p ≤ s) (hR : 1 ≤ R)
    (hl : R * (n:ℝ)^γ ≤ y) (hy : y ≤ n) : R ≤ scale s p n y := by
  have hn' : (0:ℝ) < n := by positivity
  have hs' : (0:ℝ) < s := by positivity
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hRy : R ≤ y := (le_mul_of_one_le_right (by linarith) (one_le_rpow h1 hγ)).trans hl
  have hy' : 0 < y := zero_lt_one.trans_le (hR.trans hRy)
  unfold scale
  by_cases hx : p/s ≤ 1
  · refine hRy.trans ?_
    calc
      y = y^(p/s)*y^(1-p/s) := by rw [← rpow_add hy',add_sub_cancel,rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (rpow_le_rpow hy'.le hy (by linarith)) (by positivity)
  · have hα : 0 ≤ γ*(p/s) + (1-p/s) := by
      field_simp
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (rpow_le_rpow (by positivity) hl (by positivity : 0 ≤ p/s)) (by positivity))
    rw [mul_rpow (by positivity) (by positivity),← rpow_mul hn'.le,mul_assoc,← rpow_add hn']
    exact (self_le_rpow_of_one_le hR (le_of_not_ge hx)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_rpow h1 hα))


theorem admissible.room {γ : ℝ} (h : admissible u s a γ)
    (hs : ∀ i, 0 < s i) (hn : 0 < n) (hγ : 0 ≤ γ) (hR : 1 ≤ R)
    (hl : R * (n:ℝ)^γ ≤ y) (hy : y ≤ n) : Multi.room u s a n y R := by
  induction r with
  | zero => trivial
  | succ r ih =>
    refine ⟨h.2.1.imp_right ?_,ih h.2.2 (fun i => hs i.succ)⟩
    intro hh
    exact scale_lower (hs 0) hn hγ (by unfold penalty; positivity) hh hR hl hy

end Thresholds.Multi

