import Thresholds.OffDefs

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Off

variable {X : Type*} [Fintype X] {G : SimpleGraph X} {q R m f : ℕ}

private def tuples (G : SimpleGraph X) (U : Finset X) (m : ℕ) : Set (Fin m ↪ X) :=
  {a | independent G a ∧ ∀ j, a j ∈ U}

private theorem count_all (G : SimpleGraph X) (U : Finset X) (m : ℕ) :
    (tuples G U m).ncard ≤ U.card ^ m := by
  let code (a : tuples G U m) : Fin m → U := fun j => ⟨a.val j, a.property.2 j⟩
  have hi : Function.Injective code := by
    intro a b hab
    exact Subtype.ext (Function.Embedding.ext fun i => congrArg Subtype.val (congrFun hab i))
  have h := Nat.card_le_card_of_injective code hi
  rw [Nat.card_coe_set_eq, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_coe] at h
  exact h

variable [DecidableEq X]

/-- Record the position of x and retain the other entries in order. -/
private theorem split_count (G : SimpleGraph X) (U V : Finset X) (x : X) (m : ℕ)
    (hV : ∀ y ∈ U, ¬ G.Adj x y → y ∈ V) :
    (tuples G U (m+1)).ncard ≤ (tuples G (U.erase x) (m+1)).ncard +
      (m+1) * (tuples G V m).ncard := by
  let B := {a : Fin (m+1) ↪ X | a ∈ tuples G U (m+1) ∧ ∃ i, a i = x}
  have hsub : tuples G U (m+1) ⊆ tuples G (U.erase x) (m+1) ∪ B := by
    intro a ha
    by_cases hx : ∃ i, a i = x
    · exact Or.inr ⟨ha, hx⟩
    exact Or.inl ⟨ha.1, fun j => Finset.mem_erase.mpr ⟨fun h => hx ⟨j, h⟩, ha.2 j⟩⟩
  refine (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  choose pos hpos using fun a : B => a.property.2
  let tail (a : B) : tuples G V m :=
    ⟨(pos a).succAboveEmb.trans a.val,
      fun i j => a.property.1.1 ((pos a).succAbove i) ((pos a).succAbove j),
      fun j => hV _ (a.property.1.2 ((pos a).succAbove j))
        (by rw [← hpos a]; exact a.property.1.1 _ _)⟩
  let code := fun a : B => (pos a, tail a)
  have hi : Function.Injective code := by
    intro a b h
    have he : pos a = pos b := congrArg Prod.fst h
    refine Subtype.ext (Function.Embedding.ext ?_)
    intro i
    by_cases hp : i = pos a
    · rw [hp, hpos a, he, hpos b]
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hp
    have hj : a.val ((pos a).succAbove j) = b.val ((pos b).succAbove j) :=
      congrArg (fun z : Fin (m+1) × ↥(tuples G V m) => z.2.val j) h
    rwa [← he] at hj
  have h := Nat.card_le_card_of_injective code hi
  rw [Nat.card_coe_set_eq, Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq] at h
  exact h


private def ratio (q : ℕ) : ℝ := 1 - 1 / (4 * (q : ℝ))

private theorem ratio_bounds (hq : 0 < q) : 0 ≤ ratio q ∧ ratio q ≤ 1 := by
  have h1 : (1 : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast (show 1 ≤ 4 * q by omega)
  unfold ratio
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simpa using h1)),
    sub_le_self _ (by positivity)⟩

omit [Fintype X] [DecidableEq X] in
private theorem shrink (hd : dense G q R) (hq : 0 < q) (U : Finset X) (hU : R ≤ U.card) :
    ∃ x ∈ U, ∃ V : Finset X, (∀ y ∈ U, ¬ G.Adj x y → y ∈ V) ∧
      (V.card : ℝ) ≤ U.card * ratio q := by
  classical
  obtain ⟨x, hx, hdeg⟩ := hd U hU
  let V := U.filter fun y => ¬ G.Adj x y
  let W := U.filter (G.Adj x)
  refine ⟨x, hx, V, fun _ hy hxy => Finset.mem_filter.mpr ⟨hy, hxy⟩, ?_⟩
  have hw : (U : Set X) ∩ G.neighborSet x = (W : Set X) := by
    ext y
    simp [W]
  rw [hw, Set.ncard_coe_finset] at hdeg
  have hsum : (W.card : ℝ) + V.card = U.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := U) (G.Adj x))
  rw [ratio, mul_sub, mul_one, ← mul_div_assoc, mul_one, le_sub_comm,
    div_le_iff₀ (by positivity), ← eq_sub_iff_add_eq.mpr hsum, mul_comm]
  exact_mod_cast hdeg


/-- Excluding the chosen vertex continues this round on a smaller set.
Including it records one position and passes to the next round. -/
private theorem count_step (hd : dense G q R) (hq : 0 < q) (m f C : ℕ)
    (ih : ∀ V : Finset X, (V.card : ℝ) * ratio q ^ f ≤ R → (tuples G V m).ncard ≤ C)
    (U : Finset X) (hs : (U.card : ℝ) * ratio q ^ (f+1) ≤ R) :
    (tuples G U (m+1)).ncard ≤ U.card * ((m+1) * C) := by
  obtain ⟨h0, h1⟩ := ratio_bounds hq
  revert hs
  refine Finset.strongInductionOn U ?_
  intro U rec hs
  rcases U.eq_empty_or_nonempty with hempty | hne
  · subst U
    exact (count_all G ∅ (m+1)).trans (by simp)
  have hex : ∃ x ∈ U, ∃ V : Finset X, (∀ y ∈ U, ¬ G.Adj x y → y ∈ V) ∧
      (V.card : ℝ) * ratio q ^ f ≤ R := by
    by_cases hu : R ≤ U.card
    · obtain ⟨x, hx, V, hv, hcard⟩ := shrink hd hq U hu
      refine ⟨x, hx, V, hv, ?_⟩
      rw [pow_succ', ← mul_assoc] at hs
      exact (mul_le_mul_of_nonneg_right hcard (pow_nonneg h0 f)).trans hs
    · obtain ⟨x, hx⟩ := hne
      refine ⟨x, hx, U, fun _ hy _ => hy, ?_⟩
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ h0 h1)).trans
        (Nat.cast_le.mpr (le_of_not_ge hu))
  obtain ⟨x, hx, V, hv, hsmall⟩ := hex
  have hdel := rec (U.erase x) (Finset.erase_ssubset hx)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset x U)))
      (pow_nonneg h0 _)).trans hs)
  refine (split_count G U V x m hv).trans ?_
  refine (Nat.add_le_add hdel (Nat.mul_le_mul_left (m+1) (ih V hsmall))).trans_eq ?_
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Finset.card_erase_add_one hx]


private theorem count_inside (hd : dense G q R) (hq : 0 < q) (hf : f ≤ m)
    (U : Finset X) (hs : (U.card : ℝ) * ratio q ^ f ≤ R) :
    (tuples G U m).ncard ≤ m ^ f * Fintype.card X ^ f * R ^ (m-f) := by
  induction f generalizing m U with
  | zero =>
    rw [pow_zero, mul_one] at hs
    rw [pow_zero, pow_zero, one_mul, one_mul, Nat.sub_zero]
    exact (count_all G U m).trans (Nat.pow_le_pow_left (Nat.cast_le.mp hs) m)
  | succ f ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hle : f ≤ m := Nat.le_of_succ_le_succ hf
      have h := count_step hd hq m f _ (ih hle) U hs
      refine h.trans ?_
      rw [Nat.succ_sub_succ_eq_sub, pow_succ (m+1), pow_succ (Fintype.card X)]
      calc
        _ ≤ Fintype.card X * ((m+1) * ((m+1)^f * Fintype.card X^f * R^(m-f))) :=
          Nat.mul_le_mul (Finset.card_le_univ U) (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left m.le_succ f))))
        _ = _ := by ring

theorem container_count (hd : dense G q R) (hq : 0 < q) (_hR : 0 < R) (hf : f ≤ m)
    (hsmall : (Fintype.card X : ℝ) * (1 - 1 / (4 * (q : ℝ))) ^ f ≤ R) :
    countIndependent G m ≤ m ^ f * Fintype.card X ^ f * R ^ (m-f) := by
  have hs : ((Finset.univ : Finset X).card : ℝ) * ratio q ^ f ≤ R := by
    rw [Finset.card_univ]
    exact hsmall
  simpa [tuples, countIndependent] using count_inside hd hq hf Finset.univ hs

end Thresholds.Off
end
