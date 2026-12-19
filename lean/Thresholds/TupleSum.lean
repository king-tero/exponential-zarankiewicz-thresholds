import Thresholds.Experiment

/-! Count tuples by summing containment probabilities. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Thresholds.Clean
open Finset
variable {K A Ω : Type*} [Field K] [Fintype K] [Fintype A] [Fintype Ω] {L B l : ℕ}

private theorem ncard_filter {T : Type*} [Fintype T] (S : Set T)
    [DecidablePred (· ∈ S)] : (univ.filter fun t => t ∈ S).card = S.ncard := by
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext x
  simp

private theorem avg_tuples (H : Functions K A) (X : Ω → Set A) (l : ℕ) :
    avg (fun ω => ((badTuples H (X ω) l).ncard : ℝ)) =
      ∑ t ∈ ({t : Fin l → A | ∃ a, Circuit H a t} : Set _).toFinite.toFinset,
        prob (holds X t) := by
  classical
  let F := ({t : Fin l → A | ∃ a, Circuit H a t} : Set _).toFinite.toFinset
  have hω (ω : Ω) : ((badTuples H (X ω) l).ncard : ℝ) =
      ∑ t ∈ F, if ω ∈ holds X t then 1 else 0 := by
    rw [sum_boole, Set.ncard_eq_toFinset_card]
    congr 2
    ext t
    simp [F, badTuples, holds]
  simp only [avg, hω]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro t _
  rw [sum_boole, ncard_filter, prob, Nat.card_eq_fintype_card]


private theorem cover_sum {α β : Type*} (s : Finset α) (P : Finset β) (F : β → Finset α)
    (g : α → ℝ) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ x ∈ s, ∃ i ∈ P, x ∈ F i) :
    ∑ x ∈ s, g x ≤ ∑ i ∈ P, ∑ x ∈ F i, g x := by
  classical
  calc
    _ ≤ ∑ x ∈ s, ∑ i ∈ P, if x ∈ F i then g x else 0 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨i,hi,hx⟩ := h x hx
      have ht (j : β) (_ : j ∈ P) : 0 ≤ if x ∈ F j then g x else 0 := by
        split <;> simp [hg]
      exact (ite_eq_left hx).symm.le.trans (single_le_sum ht hi)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [sum_ite_mem]
      exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun x _ _ => hg x)

omit [Fintype K] [Fintype A] in
theorem avg_badCount (H : Functions K A) (X : Ω → Set A) (s : ℕ) :
    avg (badCount H s X) =
      ∑ l ∈ Icc 4 s, avg (fun ω => ((badTuples H (X ω) l).ncard : ℝ)) := by
  unfold avg badCount
  rw [sum_comm, sum_div]


theorem tuple_sum (H : Functions K (Point K L B)) (X : Ω → Set (Point K L B))
    (vset : Finset (ℕ × ℕ × ℕ)) (Z R : (ℕ × ℕ × ℕ) → ℝ) (hR : ∀ v, 0 ≤ R v)
    (hdim : ∀ (a : Fin l → K) t, Circuit H a t → dims t a ∈ vset)
    (hz : ∀ v ∈ vset, ∀ a ∈ coeffs K l, ((stratum H a v).ncard : ℝ) ≤ Z v)
    (hr : ∀ v ∈ vset, ∀ a ∈ coeffs K l, ∀ t ∈ stratum H a v, prob (holds X t) ≤ R v) :
    avg (fun ω => ((badTuples H (X ω) l).ncard : ℝ)) ≤
      ∑ v ∈ vset, ((coeffs K l).ncard : ℝ) * (Z v * R v) := by
  classical
  let P := (coeffs K l).toFinite.toFinset
  let T := ({t : Fin l → Point K L B | ∃ a, Circuit H a t} : Set _).toFinite.toFinset
  let F (p : (ℕ × ℕ × ℕ) × (Fin l → K)) := (stratum H p.2 p.1).toFinite.toFinset
  have hcover : ∀ t ∈ T, ∃ i ∈ vset ×ˢ P, t ∈ F i := by
    intro t ht
    obtain ⟨a,ha⟩ := (Set.Finite.mem_toFinset _).mp ht
    refine ⟨(dims t a,a),mem_product.mpr ⟨hdim a t ha,(Set.Finite.mem_toFinset _).mpr ha.2.1⟩,?_⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨ha,rfl⟩
  rw [avg_tuples]
  apply (cover_sum T (vset ×ˢ P) F (fun t => prob (holds X t))
    (fun t => by unfold prob; positivity) hcover).trans
  rw [sum_product]
  apply sum_le_sum
  intro v hv
  have hp : P.card = (coeffs K l).ncard := (Set.ncard_eq_toFinset_card _).symm
  rw [← hp, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro a ha
  have ham : a ∈ coeffs K l := (Set.Finite.mem_toFinset _).mp ha
  have hc : ((F (v,a)).card : ℝ) ≤ Z v := by
    have he : (F (v,a)).card = (stratum H a v).ncard := (Set.ncard_eq_toFinset_card _).symm
    rw [he]
    exact hz v hv a ham
  refine le_trans (sum_le_card_nsmul _ _ (R v) ?_) ?_
  · intro t ht
    exact hr v hv a ham t ((Set.Finite.mem_toFinset _).mp ht)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (hR v)

end Thresholds.Clean
end

