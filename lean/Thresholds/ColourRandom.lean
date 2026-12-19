import Thresholds.ColourDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-! Independent edge colours for small alphabets. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Colour
open Filter

/-- A prescribed pattern on `I` distinct positions can be avoided simultaneously
for fewer than `|K| ^ |I|` patterns. Record the pattern and overwrite its entries
with fresh colours. The record suffices to undo the overwrite. -/
private theorem avoid_patterns {K X I W : Type*} [Fintype K] [Nonempty K]
    [Fintype X] [Fintype I] [Fintype W] (e : W → I → X) (c : W → I → K)
    (h : Fintype.card W < Fintype.card K ^ Fintype.card I) :
    ∃ χ : X → K, ∀ w : W, Function.Injective (e w) → ¬ ∀ j, χ (e w j) = c w j := by
  classical
  by_contra! bad
  choose w hinj hval using bad
  let encode : (X → K) × (I → K) → W × (X → K) :=
    fun y => (w y.1, Function.extend (e (w y.1)) y.2 y.1)
  have he : Function.Injective encode := by
    rintro ⟨f, a⟩ ⟨g, b⟩ eq
    have hw : w f = w g := congrArg Prod.fst eq
    have ha : Function.extend (e (w f)) a f = Function.extend (e (w g)) b g :=
      congrArg Prod.snd eq
    rw [hw] at ha
    apply Prod.ext
    · change f = g
      funext x
      by_cases hx : ∃ j, e (w g) j = x
      · obtain ⟨j, rfl⟩ := hx
        have hf := hval f j
        rw [hw] at hf
        exact hf.trans (hval g j).symm
      simpa only [Function.extend_apply' _ _ x hx] using congrFun ha x
    · change a = b
      funext j
      simpa only [(hinj g).extend_apply] using congrFun ha (e (w g) j)
  have hc := Fintype.card_le_of_injective encode he
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun (α := I),
    Nat.mul_comm _ (Fintype.card (X → K))] at hc
  exact (Nat.not_lt.mpr hc) (Nat.mul_lt_mul_of_pos_left h Fintype.card_pos)

private theorem insert_injective {X I J : Type*} [DecidableEq X] {E : I → Finset X}
    {x : J → X} (hE : Function.Injective E) (hx : Function.Injective x)
    (hd : ∀ j i, x j ∉ E i) :
    Function.Injective (fun u : I × J => insert (x u.2) (E u.1)) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ eq
  change insert (x j) (E i) = insert (x l) (E k) at eq
  have hm : x j ∈ insert (x l) (E k) := eq ▸ Finset.mem_insert_self _ _
  have he := (Finset.mem_insert.mp hm).resolve_right (hd j k)
  rw [he] at eq
  have hs := congrArg (fun A : Finset X => A.erase (x l)) eq
  simp only [Finset.erase_insert (hd l i), Finset.erase_insert (hd l k)] at hs
  exact Prod.ext (hE hs) (hx he)

/-- A finite witness count for independent colours on unordered edges. -/
theorem random_of_count (K : Type*) [Fintype K] [Nonempty K] {n d S L : ℕ}
    (h : (n.choose (d-1))^S * (Fintype.card K)^S * n.choose L <
      (Fintype.card K)^(S * L)) : possible K d S L n := by
  classical
  let W := ((Fin S → {E : Finset (Fin n) // E.card = d-1}) × (Fin S → K)) ×
    {A : Finset (Fin n) // A.card = L}
  let e : W → Fin S × Fin L → Finset (Fin n) := fun w j =>
    insert (w.2.val.orderEmbOfFin w.2.property j.2) (w.1.1 j.1).val
  let c : W → Fin S × Fin L → K := fun w j => w.1.2 j.1
  have hc : Fintype.card W < Fintype.card K ^ Fintype.card (Fin S × Fin L) := by
    simpa only [W, Fintype.card_prod, Fintype.card_fun, Fintype.card_finset_len,
      Fintype.card_fin] using h
  obtain ⟨χ, hχ⟩ := avoid_patterns e c hc
  refine ⟨χ, ?_⟩
  intro E hi hE _ γ
  let Y := {x : Fin n | x ∈ Set.univ ∧ (∀ i, x ∉ E i) ∧ ∀ i, χ (insert x (E i)) = γ i}
  change Y.ncard ≤ L
  by_contra! hf
  have hle : L ≤ Y.toFinset.card := by rw [← Set.ncard_eq_toFinset_card']; exact hf.le
  obtain ⟨A, hA, hL⟩ := Finset.exists_subset_card_eq hle
  let x := A.orderEmbOfFin hL
  have hx (j : Fin L) : x j ∈ Y := Set.mem_toFinset.mp (hA (A.orderEmbOfFin_mem hL j))
  refine hχ ((fun i => ⟨E i, hE i⟩, γ), ⟨A, hL⟩) ?_ (fun j => (hx j.2).2.2 j.1)
  exact insert_injective hi x.injective (fun j => (hx j).2.1)

private theorem pow_lt_factorial {q m L : ℕ} (hq : 2 ≤ q) (h : q + m ≤ L) :
    q ^ m < L.factorial := by
  have hf : 1 < q.factorial :=
    (by decide : 1 < (2 : ℕ).factorial).trans_le (Nat.factorial_le hq)
  calc
    q ^ m < q.factorial * q ^ m := lt_mul_of_one_lt_left (Nat.pow_pos (by omega)) hf
    _ ≤ q.factorial * (q+1).ascFactorial m := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left q.le_succ m).trans (Nat.pow_succ_le_ascFactorial _ _))
    _ = (q+m).factorial := Nat.factorial_mul_ascFactorial _ _
    _ ≤ _ := Nat.factorial_le h

/-- With `q^S` vertices the loss from choosing the outside vertices is at most
`1 / L!`, so the polynomial bound `L ≥ d*S^2` suffices for small alphabets. -/
theorem random_small_finite {d q S L : ℕ} (hd : 2 ≤ d) (hs : 3 ≤ S)
    (hq : 2 ≤ q) (hqs : q ≤ 2*S) (hL : d * S^2 ≤ L) :
    possible (Fin q) d S L (q^S) := by
  let : NeZero q := ⟨by omega⟩
  apply random_of_count
  rw [Fintype.card_fin, Nat.pow_mul q S L]
  let n := q ^ S
  have hbudget : q + ((d-1)*S^2 + S) ≤ L := by
    calc
      q + ((d-1)*S^2 + S) ≤ (d-1)*S^2 + S^2 := by
        nlinarith only [hqs, Nat.mul_le_mul_right S hs]
      _ = d * S^2 := by rw [← Nat.succ_mul, show (d-1).succ = d by omega]
      _ ≤ L := hL
  have htest : (n.choose (d-1))^S * q^S < L.factorial := by
    calc
      (n.choose (d-1))^S * q^S ≤ (n^(d-1))^S * q^S :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.choose_le_pow _ _) S)
      _ = q^((d-1)*S^2 + S) := by
        unfold n
        rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
        congr 1
        ring
      _ < _ := pow_lt_factorial hq hbudget
  change (n.choose (d-1))^S * q^S * n.choose L < n^L
  rcases (n.choose L).eq_zero_or_pos with hz | hz
  · rw [hz, Nat.mul_zero]
    exact Nat.pow_pos (Nat.pow_pos (by omega : 0 < q))
  refine (Nat.mul_lt_mul_of_pos_right htest hz).trans_le ?_
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow _ _

private theorem sq_le_two_pow {S : ℕ} (h : 4 ≤ S) : S^2 ≤ 2^S := by
  induction S, h using Nat.le_induction with
  | base => decide
  | succ S h ih =>
    rw [Nat.pow_succ 2 S]
    nlinarith

theorem random_small {d : ℕ} (hd : 2 ≤ d) :
    ∀ᶠ S : ℕ in atTop, ∀ (q : ℕ), 2 ≤ q → q ≤ 2*S → possible (Fin q) d S (4^S) (q^S) := by
  refine eventually_atTop.mpr ⟨max 4 d, fun S hS q hq hqs => ?_⟩
  obtain ⟨h4, hds⟩ := max_le_iff.mp hS
  apply random_small_finite hd (by omega) hq hqs
  have hs := sq_le_two_pow h4
  calc
    d * S^2 ≤ 2^S * 2^S := Nat.mul_le_mul
      (hds.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) S).trans hs)) hs
    _ = 4^S := (Nat.mul_pow 2 2 S).symm

end Thresholds.Colour
