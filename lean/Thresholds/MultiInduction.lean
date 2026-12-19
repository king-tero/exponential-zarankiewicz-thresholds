import Thresholds.MultiDegree
import Thresholds.MultiLink
import Thresholds.MultiLabel
import Thresholds.MultiShape
import Thresholds.MultiPeel
import Thresholds.MultiMoment

/-! The complete multipartite upper bound by induction. The moment estimate
only needs a weak inequality on the penalty in the remaining dimensions. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Multi
open Real Classical

variable {r n a t : ℕ} {u s : Fin r → ℕ}

def penalty (u s : Fin r → ℕ) (a : ℕ) : ℝ :=
  (product u a:ℝ) / ((∏ i, s i : ℕ):ℝ)

def allowed : ∀ {k : ℕ}, (Fin k → ℕ) → (Fin k → ℕ) → ℕ → Prop
  | 0, _, _, _ => True
  | k+1, u, s, a => u 0 ≤ s 0 ∧ product (tail u) a ≤ s 0 * ∏ i, tail s i ∧
      allowed (k := k) (tail u) (tail s) a

theorem allowed_of_match (hu : ∀ i, u i ≤ s i) (ha : ∀ i, a ≤ s i) : allowed u s a := by
  induction r with
  | zero => trivial
  | succ r ih =>
    refine ⟨hu 0, ?_, ih (fun i => hu i.succ) (fun i => ha i.succ)⟩
    rw [product,mul_comm]
    exact Nat.mul_le_mul (ha 0) (Finset.prod_le_prod (fun i _ => hu i.succ))

theorem single (u : Fin 0 → ℕ) (a : ℕ) (H : App.Host n) :
    count (box u a) H = ({x : Fin n | H {x}}.ncard).descFactorial a := by
  let X := (Σ i, Fin (u i))
  have hX : IsEmpty X := ⟨fun x => Fin.elim0 x.fst⟩
  let f : X ↪ Fin n := ⟨isEmptyElim,by intro x; exact isEmptyElim x⟩
  have hF : Partite.complete u = {∅} := by
    ext A
    have he : A = ∅ := Finset.eq_empty_of_forall_notMem (fun i => isEmptyElim i)
    let w : ∀ i, Fin (u i) := fun i => Fin.elim0 i
    have hw : Partite.transversal w = ∅ := Finset.eq_empty_of_forall_notMem (fun i => isEmptyElim i)
    rw [he,Finset.mem_singleton]
    exact iff_of_true (hw ▸ Partite.transversal_mem w) rfl
  rw [box, degree_count, Finset.sum_eq_single f, hF]
  · have hr : Set.range f = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨y,_⟩ => isEmptyElim y
    simp [degree,hr]
  · intro g _ hg
    exact (hg (Function.Embedding.ext (fun i => isEmptyElim i))).elim
  · exact fun h => (h (Finset.mem_univ f)).elim

private theorem base (u s : Fin 0 → ℕ) (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n t : ℕ}, 0 < n → 0 < t → ∀ H : App.Host n, count (box s t) H = 0 →
      (count (box u a) H : ℝ) ≤ C * (t:ℝ)^(penalty u s a) * (n:ℝ)^((volume u a:ℝ)-penalty u s a) := by
  refine ⟨1,zero_lt_one,?_⟩
  intro n t _ _ H hz
  rw [single,Nat.descFactorial_eq_zero_iff_lt] at hz
  rw [single]
  simp only [volume,penalty,product,Finset.univ_eq_empty,Finset.sum_empty,Finset.prod_empty,
    Nat.zero_add,one_mul,Nat.cast_one,div_one,sub_self,rpow_zero,mul_one,rpow_natCast]
  exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hz.le a)

theorem link_bound {u s : Fin r → ℕ} (hs : ∀ i, 0 < s i) (ht : 0 < t)
    {C : ℝ} (hC : 0 < C)
    (ih : ∀ H : App.Host n, count (box s t) H = 0 →
      (count (box u a) H : ℝ) ≤ C * (n:ℝ)^((volume u a:ℝ)-penalty u s a))
    (hn : 0 < n) {H : App.Host n} {b : ℕ} (hz : count (extend (box s t) b) H = 0) :
    (count (extend (box u a) b) H:ℝ) ≤ C * (n:ℝ)^((volume u a:ℝ)-penalty u s a+b) := by
  refine (Nat.cast_le.mpr (link_count _ _ _)).trans ?_
  rw [Nat.cast_sum]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun g : Fin b ↪ Fin n =>
    fun _ => ih (link H g) (link_zero (box_covers hs ht) hz g))
  refine hsum.trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,rpow_add (by positivity : (0:ℝ)<n),rpow_natCast,← mul_assoc C, mul_comm (C * _) ((n:ℝ)^b)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow n b) (by positivity)

theorem volume_step {u : Fin (r+1) → ℕ} {a : ℕ} : volume u a = volume (tail u) a + u 0 := by
      simp only [volume, Fin.sum_univ_succ, tail]
      omega

theorem penalty_step {u s : Fin (r+1) → ℕ} (a : ℕ) (hs0 : 0 < s 0) : penalty u s a = penalty (tail u) (tail s) a * u 0 / s 0 := by
      rw [penalty,penalty, product,product, Fin.prod_univ_succ,Fin.prod_univ_succ]
      change (((u 0 * ∏ i, tail u i) * a:ℕ):ℝ) / ((s 0 * ∏ i, tail s i:ℕ):ℝ) =
        ((↑((∏ i, tail u i) * a:ℕ)):ℝ) / _ * _ / _
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      field_simp

/-- The constant is uniform in the size t of the last forbidden part. -/
theorem inductive_uniform (u s : Fin r → ℕ) (a : ℕ) (hs : ∀ i, 0 < s i) (h : allowed u s a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n t : ℕ}, 0 < n → 0 < t → ∀ H : App.Host n, count (box s t) H = 0 →
      (count (box u a) H:ℝ) ≤ C * (t:ℝ)^(penalty u s a) * (n:ℝ)^((volume u a:ℝ)-penalty u s a) := by
  induction r with
  | zero => exact base u s a
  | succ r ih =>
    obtain ⟨hb, hp, h'⟩ := h
    have hs' : ∀ i, 0 < tail s i := fun i => hs i.succ
    have hprod : 0 < ∏ i, tail s i := Finset.prod_pos (fun i _ => hs' i)
    have hp' : penalty (tail u) (tail s) a ≤ s 0 :=
      (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hp)
    obtain ⟨C,hC,hc⟩ := ih (tail u) (tail s) hs' h'
    have hp0 : 0 ≤ penalty (tail u) (tail s) a := by unfold penalty; positivity
    obtain ⟨D,hD,hD'⟩ := moment_uniform (v := volume (tail u) a) (hs 0) hb hp' hp0 hC
    refine ⟨D,hD,?_⟩
    intro n t hn ht H hz
    rw [peel] at hz ⊢
    have hsum := link_bound hs' ht (C := C * (t:ℝ)^(penalty (tail u) (tail s) a))
      (by positivity) (hc hn ht) hn hz
    rw [degree_count] at hsum ⊢
    have hcard : Fintype.card (V (tail u) a ↪ Fin n) ≤ n^volume (tail u) a := by
      rw [Fintype.card_embedding_eq,Fintype.card_fin,← Nat.card_eq_fintype_card,vertices]
      exact Nat.descFactorial_le_pow _ _
    refine (hD' hn ht hcard _ hsum).trans_eq ?_
    rw [penalty_step a (hs 0),volume_step,Nat.cast_add]

theorem inductive_bound (u s : Fin r → ℕ) (a t : ℕ) (hs : ∀ i, 0 < s i) (ht : 0 < t)
    (h : allowed u s a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ H : App.Host n, count (box s t) H = 0 →
      (count (box u a) H:ℝ) ≤ C * (n:ℝ)^((volume u a:ℝ)-penalty u s a) := by
  obtain ⟨C,hC,hc⟩ := inductive_uniform u s a hs h
  exact ⟨C * (t:ℝ)^(penalty u s a),by positivity,fun hn => hc hn ht⟩

end Thresholds.Multi

