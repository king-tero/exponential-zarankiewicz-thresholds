import Thresholds.LocalArray
import Thresholds.SidedUniform

/-! Row-dependent densities with a local restriction on the forbidden lists. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Sided

open Thresholds.Geo Real Filter

variable {m n s t d w T : ℕ} {W : Set (Fin s ↪ Fin m)}

theorem local_finite (K : Type*) [Field K] [Fintype K] (hq : 2^40 ≤ Fintype.card K)
    (hs : 2 ≤ s) (hT : 2*s^2 ≤ T) (hw : w = extra s T 0)
    (hW : pinned W d) (hd : (d:ℝ) ≤ (Fintype.card K:ℝ)^((T:ℝ)/2))
    (hn : n ≤ Fintype.card K ^ s)
    (h : Fin m → ℕ) (hh : ∀ i, h i ≤ Fintype.card K)
    (ht : ∀ r ∈ W, (∏ j, h (r j)) * (2^(s+w) * degreeProduct T w) < t) :
    ∃ A : Fin m → Fin n → Prop, avoidsOn A W t ∧
      ∀ i, (1 - 1 / √(Fintype.card K)) * h i * n ≤ (Fintype.card K:ℝ) * {j | A i j}.ncard := by
  obtain ⟨Y,hY,hF⟩ := local_array K hq hs hT hw
  obtain ⟨F,hf⟩ := hF W hW hd
  obtain ⟨A,hA,ha⟩ := select_on (by omega) hf h hh ht n
  exact ⟨A,hA,fun i => size_transfer (by omega) hn hY (by exact_mod_cast ha i)⟩

/-- There is no upper bound on the number of rows. Each position of each
list contributes only through its number of completions. -/
theorem local_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ {m n s t d : ℕ} {a : ℝ} {W : Set (Fin s ↪ Fin m)},
      1 ≤ n → 2 ≤ s → 1 ≤ a → pinned W d → (d:ℝ) ≤ (n:ℝ)^(a*s) →
      X ≤ (n:ℝ)^(1/(s:ℝ)) → ∀ h : Fin m → ℕ, (∀ i, (h i:ℝ) ≤ (n:ℝ)^(1/(s:ℝ))) →
      (∀ r ∈ W, (∏ j, h (r j)) * sidedWidth a s < t) →
      ∃ A : Fin m → Fin n → Prop, avoidsOn A W t ∧
        ∀ i, (1-ε) * (h i:ℝ) * (n:ℝ)^(1-1/(s:ℝ)) ≤ ({j | A i j}.ncard:ℝ) := by
  have hd : 0 < ε/2 := by positivity
  obtain ⟨X, hX⟩ := eventually_atTop.1 (prime_above hd (2^40) 1)
  refine ⟨X, ?_⟩
  intro m n s t d a W hn hs ha hW hz hx h hh ht
  obtain ⟨q,hp,hq,hxq,hq',hv⟩ := hX _ hx
  have : Fact q.Prime := ⟨hp⟩
  have hcard := ZMod.card q
  obtain ⟨A,hA,hE⟩ := local_finite (n := n) (t := t) (ZMod q)
    (by rwa [hcard]) hs (target_large ha) rfl hW
    (by rw [hcard]; exact workload hn hs ha hz hxq)
    (by rw [hcard]; exact (root_le_iff (by omega)).mp hxq)
    h (fun i => by rw [hcard]; exact_mod_cast (hh i).trans hxq) ht
  rw [hcard] at hE
  refine ⟨A,hA,fun i => ?_⟩
  simpa only [show 2 * (ε / 2) = ε by ring] using transfer_density hn hs hd hxq hq' hv (hE i)

end Thresholds.Sided

