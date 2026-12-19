import Thresholds.HardDefs

/-! Partition independent sets by their restriction to the complement of a fixed set. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Hard

variable {X : Type*} [DecidableEq X] (G : SimpleGraph X) {W Y : Finset X}

theorem sum_split (hW : W ⊆ Y) (f : Finset X → ℝ) :
    (∑ I ∈ family G Y, f I) =
      ∑ J ∈ family G (Y \ W), ∑ B ∈ family G (free G W J), f (J ∪ B) := by
  classical
  rw [Finset.sum_sigma' (σ := fun _ => Finset X)]
  symm
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2) (fun I => ⟨I \ W, I ∩ W⟩)
    ?_ ?_ ?_ (fun I _ => Finset.sdiff_union_inter I W) (fun _ _ => rfl)
  · rintro ⟨J, B⟩ hp
    obtain ⟨hJ, hB⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hJY, hsJ⟩ := (mem_family G).mp hJ
    obtain ⟨hBF, hsB⟩ := (mem_family G).mp hB
    have hBW : B ⊆ W := hBF.trans (Finset.filter_subset _ _)
    have hcross (x : X) (hx : x ∈ B) := (Finset.mem_filter.mp (hBF hx)).2
    refine (mem_family G).mpr ⟨Finset.union_subset (hJY.trans Finset.sdiff_subset)
      (hBW.trans hW), ?_⟩
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hsJ x hx y hy
    · exact fun hxy => hcross y hy x hx hxy.symm
    · exact hcross x hx y hy
    · exact hsB x hx y hy
  · intro I hI
    obtain ⟨hIY, hsI⟩ := (mem_family G).mp hI
    have hs {A : Finset X} (hA : A ⊆ I) : stable G A :=
      fun x hx y hy => hsI x (hA hx) y (hA hy)
    refine Finset.mem_sigma.mpr ⟨(mem_family G).mpr
      ⟨Finset.sdiff_subset_sdiff hIY (Finset.Subset.refl W), hs Finset.sdiff_subset⟩,
      (mem_family G).mpr ⟨?_, hs Finset.inter_subset_left⟩⟩
    intro x hx
    obtain ⟨hxI, hxW⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_filter.mpr ⟨hxW, fun y hy => hsI x hxI y (Finset.mem_sdiff.mp hy).1⟩
  · rintro ⟨J, B⟩ hp
    obtain ⟨hJ, hB⟩ := Finset.mem_sigma.mp hp
    have hd : Disjoint J W := (Finset.subset_sdiff.mp ((mem_family G).mp hJ).1).2
    have hBW : B ⊆ W := ((mem_family G).mp hB).1.trans (Finset.filter_subset _ _)
    simp only [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hd,
      Finset.sdiff_eq_empty_iff_subset.mpr hBW, Finset.union_empty, Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.inter_eq_left.mpr hBW, Finset.empty_union]

theorem split_at {x : X} (_hx : x ∈ Y) {J : Finset X}
    (hJ : J ∈ family G (Y \ insert x (neigh G Y x))) :
    free G (insert x (neigh G Y x)) J = insert x (free G (neigh G Y x) J) := by
  have hfree : ∀ y ∈ J, ¬ G.Adj x y := by
    intro y hy hxy
    obtain ⟨hyY, hout⟩ := Finset.mem_sdiff.mp (((mem_family G).mp hJ).1 hy)
    exact hout (Finset.mem_insert_of_mem ((mem_neigh G).mpr ⟨hyY, hxy⟩))
  unfold free
  rw [Finset.filter_insert, ite_eq_left hfree]

end Thresholds.Hard
