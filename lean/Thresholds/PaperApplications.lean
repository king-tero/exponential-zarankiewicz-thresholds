import Thresholds.PaperMain
import Thresholds.AppConsequences
import Thresholds.OffRamsey

/-! Corollary 4 for arbitrary bases, unlabelled images and least forcing orders. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Paper

open Filter Finset
noncomputable section

variable {d S h t s m v k : ℕ}

/-- Corollary 4(1). A single uniform host excludes every injected base with S edges. -/
theorem extremal (hd : 2 ≤ d) (hS : 2 ≤ S) (hh : 0 < h)
    (ht : h^S * productBound d S < t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ H : Set (Finset (Fin n)), (∀ e ∈ H, e.card = d) ∧
      (∀ {X : Type*} (F : Finset (Finset X)), F.card = S → (∀ e ∈ F, e.card = d-1) →
        ¬ App.containsCone (· ∈ H) F t) ∧
      ((h:ℝ)/d.factorial - ε)*(n:ℝ)^((d:ℝ)-1/(S:ℝ)) ≤ (H.ncard:ℝ) := by
  filter_upwards [App.extremal_lower hd hS hh ht he] with n hn
  obtain ⟨H,hH,hsize⟩ := hn
  refine ⟨{e | e.card = d ∧ H e},fun _ he => he.1,?_,hsize⟩
  rintro X F hc hu ⟨g,hg⟩
  exact App.excludes_cone hH F hc hu ⟨g,fun e he j => (hg e he j).2⟩

/-- Finite Ramsey for uniform sets. At the successor step each edge of an
intermediate set gets its colour from one of its vertices. -/
private theorem monochromatic (k d r : ℕ) :
    ∃ N : ℕ, ∀ {n : ℕ} (U : Finset (Fin n)), N ≤ U.card → ∀ χ : Finset (Fin n) → Fin k,
      ∃ V ⊆ U, r ≤ V.card ∧ ∃ c, ∀ e ⊆ V, e.card = d → χ e = c := by
  induction d generalizing r with
  | zero =>
    refine ⟨r,fun U hU χ => ⟨U,Subset.rfl,hU,χ ∅,?_⟩⟩
    intro e _ he
    rw [card_eq_zero.mp he]
  | succ d ih =>
    have rows (m : ℕ) :
        ∃ N : ℕ, ∀ {n : ℕ} (U : Finset (Fin n)), N ≤ U.card → ∀ χ : Finset (Fin n) → Fin k,
          ∃ V ⊆ U, m ≤ V.card ∧ ∃ f : Fin n → Fin k,
            ∀ e ⊆ V, e.card = d+1 → ∃ x ∈ e, χ e = f x := by
      induction m with
      | zero =>
        refine ⟨0,fun U _ χ => ⟨∅,empty_subset U,Nat.zero_le _,fun _ => χ ∅,?_⟩⟩
        intro e he hc
        have h := card_le_card he
        rw [card_empty] at h
        omega
      | succ m hm =>
        obtain ⟨M,hM⟩ := hm
        obtain ⟨L,hL⟩ := ih M
        refine ⟨L+1,?_⟩
        intro n U hU χ
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
        obtain ⟨V,hV,hsize,c,hc⟩ :=
          hL (U.erase x) (by rw [card_erase_of_mem hx]; omega) (fun e => χ (insert x e))
        obtain ⟨W,hW,hw,f,hf⟩ := hM V hsize χ
        obtain ⟨hsub,hxW⟩ := subset_erase.mp (hW.trans hV)
        refine ⟨insert x W, insert_subset hx hsub, by rw [card_insert_of_notMem hxW]; omega,
          Function.update f x c,?_⟩
        intro e he hcard
        have he' := subset_insert_iff.mp he
        by_cases hxe : x ∈ e
        · refine ⟨x,hxe,?_⟩
          have ha := hc (e.erase x) (he'.trans hW) (by rw [card_erase_of_mem hxe]; omega)
          simpa only [insert_erase hxe, Function.update_self] using ha
        · rw [erase_eq_of_notMem hxe] at he'
          obtain ⟨y,hy,hy'⟩ := hf e he' hcard
          have hne : y ≠ x := by rintro rfl; exact hxe hy
          exact ⟨y,hy,by rwa [Function.update_of_ne hne]⟩
    obtain ⟨N,hN⟩ := rows (k*r+1)
    refine ⟨N,?_⟩
    intro n U hU χ
    obtain ⟨V,hV,hsize,f,hf⟩ := hN U hU χ
    obtain ⟨c,_,hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s:=V) (t:=univ) (f:=f) (n:=r) (fun _ _ => mem_univ _) (by simpa using hsize)
    refine ⟨_,(filter_subset (fun x => f x = c) V).trans hV,hc.le,c,?_⟩
    intro e he hcard
    obtain ⟨x,hx,hχ⟩ := hf e (he.trans (filter_subset _ _)) hcard
    exact hχ.trans (mem_filter.mp (he hx)).2

variable {X : Type*}

/-- Colour just the d-sets. A monochromatic copy uses a single injection of the
base and all t apex vertices, as in `App.containsCone`. -/
def forces (k n d t : ℕ) (F : Finset (Finset X)) : Prop :=
  ∀ χ : {e : Finset (Fin n) // e.card = d} → Fin k, ∃ c,
    App.containsCone (fun e => ∃ h : e.card = d, χ ⟨e,h⟩ = c) F t

def diagonalNumber (k d t : ℕ) (F : Finset (Finset X)) : ℕ :=
  sInf {n | forces k n d t F}

theorem diagonal_least [Finite X] (hk : 0 < k) (hd : 2 ≤ d)
    (F : Finset (Finset X)) (hu : ∀ e ∈ F, e.card = d-1) :
    IsLeast {n | forces k n d t F} (diagonalNumber k d t F) := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨N,hN⟩ := monochromatic k d (Fintype.card (X ⊕ Fin t))
  suffices h : forces k N d t F from
    ⟨Nat.sInf_mem ⟨N,h⟩,fun _ ha => Nat.sInf_le ha⟩
  intro χ
  let ψ (e : Finset (Fin N)) := if he : e.card = d then χ ⟨e,he⟩ else ⟨0,hk⟩
  obtain ⟨V,_,hv,c,hc⟩ := hN univ (by simp) ψ
  rw [← Fintype.card_coe] at hv
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le hv
  let g : X ⊕ Fin t ↪ Fin N := b.trans (Function.Embedding.subtype _)
  have hg (x) : g x ∈ V := (b x).property
  refine ⟨c,g,?_⟩
  intro e he j
  let a : X ↪ Fin N := Function.Embedding.inl.trans g
  have hsub : e.map a ⊆ V := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_map.mp hy
    exact hg (.inl x)
  have hnew : g (.inr j) ∉ e.map a := by
    intro hmem
    obtain ⟨x,_,hx⟩ := mem_map.mp hmem
    exact Sum.inl_ne_inr (g.injective hx)
  have hcard := extension_size hd ((card_map a).trans (hu e he)) hnew
  refine ⟨hcard,?_⟩
  simpa only [ψ, dite_eq_left hcard] using hc _ (insert_subset (hg (.inr j)) hsub) hcard

/-- Corollary 4(1) for the least forcing order, simultaneously for all finite bases. -/
theorem diagonal (hd : 2 ≤ d) (hS : 2 ≤ S) (hh : 0 < h)
    (ht : h^S * productBound d S < t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ {Y : Type*} [Finite Y] (F : Finset (Finset Y)),
      F.card = S → (∀ e ∈ F, e.card = d-1) →
      (1-ε)*((h:ℝ)*k)^S < (diagonalNumber k d t F : ℝ) := by
  filter_upwards [App.diagonal_lower hd hS hh ht he, eventually_ge_atTop 1] with k hw hk
  obtain ⟨n,hn,χ,hχ⟩ := hw
  intro Y _ F hc hu
  refine lt_of_le_of_lt hn (Nat.cast_lt.mpr ?_)
  by_contra! h
  let f := Fin.castLEEmb h
  have hforce : forces k (diagonalNumber k d t F) d t F := (diagonal_least hk hd F hu).1
  obtain ⟨c,g,hg⟩ := hforce (fun e => χ (e.val.map f))
  refine App.excludes_cone (hχ c) F hc hu ⟨g.trans f,?_⟩
  intro e he j
  obtain ⟨_,hcol⟩ := hg e he j
  dsimp only at hcol
  rw [map_insert, Finset.map_map] at hcol
  exact hcol

/-- Corollary 4(2). An image records both the vertex set and the edge family,
so copies are unlabelled even in the presence of isolated vertices. -/
theorem copies (hd : 2 ≤ d) (hS : 2 ≤ S) (ht : productBound d S < t)
    (J : Finset (Finset (Fin v))) (hJ : ∀ e ∈ J, e.card = d) (he : J.card ≤ S^2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ H : Set (Finset (Fin n)), (∀ e ∈ H, e.card = d) ∧
      (∀ {Y : Type*} (F : Finset (Finset Y)), F.card = S → (∀ e ∈ F, e.card = d-1) →
        ¬ App.containsCone (· ∈ H) F t) ∧
      (1/(App.automorphisms J:ℝ)-ε)*(n:ℝ)^((v:ℝ)-(J.card:ℝ)/S) ≤
        ((App.copyImages J (· ∈ H)).ncard:ℝ) := by
  filter_upwards [App.four_squares hd hS ht J hJ (by omega) hε] with n hn
  obtain ⟨H,hu,havoid,hsize⟩ := hn
  rw [App.copies_eq_ncard_images] at hsize
  exact ⟨{e | H e},hu,fun F hc hf => App.excludes_cone havoid F hc hf,hsize⟩

def cliqueMaximum (n m s t : ℕ) : ℕ :=
  sSup (Set.range (fun G : {G : SimpleGraph (Fin n) //
    (completeBipartiteGraph (Fin s) (Fin t)).Free G} => (G.val.cliqueSet m).ncard))

/-- The graph case of Corollary 4(2) for the actual maximum over free graphs. -/
theorem clique_order (hs : 2 ≤ s) (hm : 2 ≤ m) (hms : m ≤ s+1)
    (ht : productBound 2 s < t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^((m:ℝ)-(m.choose 2:ℝ)/s) ≤ (cliqueMaximum n m s t:ℝ) ∧
      (cliqueMaximum n m s t:ℝ) ≤ C*(n:ℝ)^((m:ℝ)-(m.choose 2:ℝ)/s) := by
  rw [graph_level hs] at ht
  obtain ⟨c,C,hc,hC,h⟩ := App.clique_order hs hm hms ht
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨⟨G,hG,hl⟩,hu⟩ := hn
  let f := fun G : {G : SimpleGraph (Fin n) //
    (completeBipartiteGraph (Fin s) (Fin t)).Free G} => (G.val.cliqueSet m).ncard
  have hmem : (G.cliqueSet m).ncard ∈ Set.range f := ⟨⟨G,hG⟩,rfl⟩
  have hbd := (Set.finite_range f).bddAbove
  obtain ⟨A,ha⟩ := Nat.sSup_mem ⟨_,hmem⟩ hbd
  refine ⟨hl.trans (Nat.cast_le.mpr (le_csSup hbd hmem)),?_⟩
  exact (Nat.cast_le.mpr ha.ge).trans (hu A.val A.property)

/-- Corollary 4(3) with k bipartite colours and one clique colour. -/
theorem off_diagonal (hs : 2 ≤ s) (hk : 3 ≤ k) (ht : productBound 2 s < t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c*((n:ℝ)/Real.log n)^s ≤ Off.number k s t n ∧
      (Off.number k s t n:ℝ) ≤ C*((n:ℝ)/Real.log n)^s := by
  rw [graph_level hs] at ht
  exact Off.ramsey_order hs hk ht

end
end Thresholds.Paper
