import Thresholds.ColourDefs

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Colour

open MvPolynomial Thresholds.Clean

variable {K : Type*} {S T : ℕ}

private def pointFn (x : Point K S 0) : Fin S ⊕ Fin 0 → K := Sum.elim x.1 x.2

private theorem pointFn_injective : Function.Injective (pointFn (K := K) (S := S)) := by
  intro x y h
  exact Prod.ext (funext fun i => congrFun h (.inl i)) (funext fun i => congrFun h (.inr i))

variable [Field K]

private theorem eval_full (x : Point K S 0) (f : polyT K S 0 T) :
    evaluation K (polyT K S 0 T) x f = eval (pointFn x) f.val :=
  polyEval_apply f.val x

theorem full_one (K : Type*) [Field K] (S T : ℕ) :
    ∃ a : ↥(polyT K S 0 T), ∀ x, evaluation K (polyT K S 0 T) x a = 1 := by
  refine ⟨⟨1, (mem_restrictTotalDegree _ _ _).mpr (by simp)⟩, fun x => ?_⟩
  exact (eval_full x _).trans (map_one _)

private theorem separator {n : ℕ} (t : Fin n → Point K S 0) (ht : Function.Injective t)
    (hn : n ≤ T) (i : Fin n) :
    ∃ a : ↥(polyT K S 0 T), evaluation K (polyT K S 0 T) (t i) a ≠ 0 ∧
      ∀ j, j ≠ i → evaluation K (polyT K S 0 T) (t j) a = 0 := by
  have hex (j : Fin n) : ∃ f : Poly K S 0, f.totalDegree ≤ 1 ∧
      eval (pointFn (t i)) f ≠ 0 ∧ (j ≠ i → eval (pointFn (t j)) f = 0) := by
    by_cases h : j = i
    · exact ⟨1, by simp, by simp, fun h' => False.elim (h' h)⟩
    have hne : pointFn (t i) ≠ pointFn (t j) := fun he => h (ht (pointFn_injective he)).symm
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
    refine ⟨X r - C (pointFn (t j) r), (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _),
      ?_, ?_⟩
    · simpa only [map_sub, eval_X, eval_C, sub_ne_zero] using hr
    · intro _
      rw [map_sub, eval_X, eval_C, sub_self]
  choose f hd hne hz using hex
  have hdeg : (∏ j, f j).totalDegree ≤ T := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have h := Finset.sum_le_card_nsmul Finset.univ (fun j => (f j).totalDegree) 1 (fun j _ => hd j)
    exact h.trans (by simpa using hn)
  let a : ↥(polyT K S 0 T) := ⟨∏ j, f j, (mem_restrictTotalDegree _ _ _).mpr hdeg⟩
  have he (j) : evaluation K (polyT K S 0 T) (t j) a = ∏ r, eval (pointFn (t j)) (f r) :=
    (eval_full (t j) a).trans (map_prod (eval (pointFn (t j))) f Finset.univ)
  refine ⟨a, ?_, ?_⟩
  · rw [he]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hne j)
  · intro j hj
    rw [he]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hz j hj)

theorem full_strong_degree (K : Type*) [Field K] {J : ℕ} (hT : J ≤ T) :
    strong K (evaluation K (polyT K S 0 T)) J Set.univ := by
  intro n hn t ht _
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  obtain ⟨a, hi, hj⟩ := separator t ht (hn.trans hT) i
  have h := LinearMap.congr_fun hc a
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [hj j hji, mul_zero])
    (fun h => (h (Finset.mem_univ i)).elim)] at h
  exact (mul_eq_zero.mp h).resolve_right hi

theorem full_strong (K : Type*) [Field K] (hT : S ≤ T) :
    strong K (evaluation K (polyT K S 0 T)) S Set.univ := full_strong_degree K hT

variable (L : Type*) [Field L] [Algebra K L]

private def lifted (_ : ℕ) (f : polyT K S 0 T) : Poly L S 0 :=
  map (algebraMap K L) f.val

private theorem lifted_degree (i : ℕ) (f : polyT K S 0 T) :
    (lifted L i f).totalDegree ≤ T := by
  have hdeg := (mem_restrictTotalDegree _ _ _).mp f.property
  unfold lifted totalDegree
  rw [support_map_of_injective _ (algebraMap K L).injective]
  exact hdeg

variable [IsAlgClosed L]

private theorem rational_count (hT : 1 ≤ T) (x : Fin S → ↥(polyT K S 0 T))
    (hf : (zeroLocus L (Geo.stage ⊥ (lifted L) x)).Finite) :
    {y | ∀ i, evaluation K (polyT K S 0 T) y (x i) = 0}.ncard ≤ T ^ S := by
  rw [Geo.stage, sup_of_le_right bot_le] at hf
  have hb := Bezout.bezout_points (fun i : Fin S => lifted L i (x i)) (fun _ => T)
    (fun _ => hT) (fun i => lifted_degree L i (x i)) hf
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  let e := fun y : Point K S 0 => algebraMap K L ∘ pointFn y
  have he : Function.Injective e := by
    intro y z h
    exact pointFn_injective (funext fun i => (algebraMap K L).injective (congrFun h i))
  refine (Set.ncard_le_ncard_of_injOn e ?_ he.injOn hf).trans hb
  intro y hy
  rw [zeroLocus_span]
  rintro _ ⟨i, rfl⟩
  change aeval (e y) (lifted L i (x i)) = 0
  rw [aeval_eq_eval, lifted, eval_map, show e y = algebraMap K L ∘ pointFn y by rfl,
    ← eval₂_comp, ← eval_full, hy i, map_zero]

private theorem full_infinite [Fintype K] (S : ℕ) (hT : 1 ≤ T) :
    prob {x : Fin S → ↥(polyT K S 0 T) | ¬ (zeroLocus L (Geo.stage ⊥ (lifted L) x)).Finite} ≤
      (S : ℝ) * (T : ℝ) ^ S * (Fintype.card K : ℝ) ^ (-((T : ℝ) + 1)) := by
  classical
  let : Finite (polyT K S 0 T) := Module.finite_of_finite K
  let : Fintype (polyT K S 0 T) := Fintype.ofFinite _
  rw [mul_assoc]
  refine Geo.finite_failure (A := fun _ => ↥(polyT K S 0 T)) (g := lifted L)
    (I := ⊥) (n := S) ?_ (by positivity) (by positivity) ?_ ?_
  · intro p _
    simpa using Geo.dim_le p
  · intro i hi y
    rw [Geo.stage, sup_of_le_right bot_le]
    have hb := Bezout.bezout_components (fun j : Fin i => lifted L j (y j))
      (fun _ => T) (fun _ => hT) (fun j => lifted_degree L j (y j))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
    exact_mod_cast hb.trans (Nat.pow_le_pow_right hT hi.le)
  · intro i hi y p hp
    rw [Geo.stage, sup_of_le_right bot_le] at hp
    have hd := Geo.dimension_of_cuts (fun j : Fin i => lifted L j (y j)) hp
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.add_zero] at hd
    have hc : Geo.indepOn p id (Geo.dim p) := Geo.coords hp.1.1
    have h1 := Geo.indepOn_shrink (show 1 ≤ Geo.dim p by omega) hc
    have hmem (c : Fin 1 → Fin S ⊕ Fin 0) (f : MvPolynomial (Fin 1) K)
        (h : f.totalDegree ≤ T) : rename (id ∘ c) f ∈ polyT K S 0 T :=
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_rename_le _ _).trans h)
    have hb := Geo.contains_bound (U := polyT K S 0 T) h1 hmem
    rw [Nat.choose_one_right, Nat.add_comm 1 T, Nat.cast_add, Nat.cast_one] at hb
    exact hb

theorem full_failure (K : Type*) [Field K] [Fintype K] (hs : 2 ≤ S) (hT : S ≤ T) :
    prob {f : Fin S → ↥(polyT K S 0 T) |
      T ^ S < {x | ∀ i, evaluation K (polyT K S 0 T) x (f i) = 0}.ncard} ≤
      (S : ℝ) * (T : ℝ) ^ S * (Fintype.card K : ℝ) ^ (-((T : ℝ) + 1)) := by
  let : Finite (polyT K S 0 T) := Module.finite_of_finite K
  have hpos : 1 ≤ T := by omega
  refine (Geo.prob_mono ?_).trans (full_infinite (K := K) (AlgebraicClosure K) S hpos)
  exact fun x hx hf => hx.not_ge (rational_count (AlgebraicClosure K) hpos x hf)

end Thresholds.Colour
end
