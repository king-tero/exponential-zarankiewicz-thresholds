import Mathlib.Data.Set.Card.Arithmetic

/-! Counting a coordinatewise lift over a finite set of target points. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Bezout

open scoped ENat

/-- The coordinate fibres need only have the prescribed sizes at values
attained in S. This counting argument works over any ambient type K. -/
theorem lift_ncard {K σ : Type*} [Fintype σ] {S : Set (σ → K)} (hS : S.Finite)
    {p : σ → K → K} {w : σ → ℕ}
    (h : ∀ i, ∀ y ∈ (fun x : σ → K ↦ x i) '' S,
      Set.Finite {a | p i a = y} ∧ Set.ncard {a | p i a = y} = w i) :
    let U := {x : σ → K | (fun i ↦ p i (x i)) ∈ S}
    U.Finite ∧ U.ncard = S.ncard * ∏ i, w i := by
  intro U
  let F (x : σ → K) (i : σ) := p i (x i)
  let fibre (y : σ → K) := Set.pi Set.univ (fun i ↦ {a | p i a = y i})
  have hmem (x y : σ → K) : x ∈ fibre y ↔ F x = y := by
    simp [fibre, Set.mem_pi, F, funext_iff]
  have hu : U = ⋃ y ∈ S, fibre y := by
    ext x
    change F x ∈ S ↔ _
    simp only [Set.mem_iUnion₂, hmem]
    exact ⟨fun hx ↦ ⟨_, hx, rfl⟩, by rintro ⟨_, hy, rfl⟩; exact hy⟩
  have hd : S.PairwiseDisjoint fibre := by
    intro y _ z _ hyz
    exact Set.disjoint_left.mpr fun x hx hz ↦
      hyz (((hmem x y).mp hx).symm.trans ((hmem x z).mp hz))
  have hc : U.encard = ↑(S.ncard * ∏ i, w i) := by
    rw [hu, hS.encard_biUnion hd, finsum_mem_eq_finite_toFinset_sum _ hS]
    calc
      _ = ∑ _y ∈ hS.toFinset, (↑(∏ i, w i) : ℕ∞) := by
        apply Finset.sum_congr rfl
        intro y hy
        unfold fibre
        rw [Set.encard_pi_eq_prod_encard, Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro i _
        obtain ⟨hfin, hn⟩ := h i (y i) ⟨y, hS.mem_toFinset.mp hy, rfl⟩
        rw [← hfin.cast_ncard_eq, hn]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, S.ncard_eq_toFinset_card hS]
  exact ⟨Set.finite_of_encard_eq_coe hc, by rw [Set.ncard_def, hc, ENat.toNat_natCast]⟩

end Thresholds.Bezout
