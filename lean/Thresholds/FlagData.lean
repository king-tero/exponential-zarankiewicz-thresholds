import Thresholds.FlagDefs

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Flag

open Module

/-- The five parameters fixed before choosing the compressed spaces. -/
structure Params (l : ℕ) where
  H : Fin (l + 1)
  z : Fin (l + 1)
  j : Fin (l + 1)
  k' : Fin (l + 1)
  j' : Fin (l + 1)

variable {l : ℕ}

def cap (p : Params l) := l / 2 - p.H.val

structure Valid (p : Params l) (k c δ : ℕ) : Prop where
  hH : p.H.val ≤ l / 2
  hjk : p.j.val ≤ k
  hjz : p.j.val ≤ p.z.val
  hr : p.z.val + k ≤ c + p.j.val
  hz : p.z.val ≤ cap p
  hdelta : (δ : ℝ) ≤ p.H.val + (p.z.val : ℝ) + 3 * ((l : ℝ) / 2 - c) +
    (4 * Real.sqrt l + 1)
  hsub : p.j'.val ≤ p.j.val
  hcodim : p.j.val + p.k'.val ≤ k + p.j'.val
  hB : 2 * p.k'.val + p.H.val ≤ l
  hν : k + 2 ≤ p.k'.val + 4 * compressionSize l

end Thresholds.Flag

