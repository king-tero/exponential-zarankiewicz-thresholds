import Thresholds.MultiInduction

/-! All d-edges meeting the first k vertices. -/

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Multi

def star (n k d : ℕ) : App.Host n :=
  fun e => e.card = d ∧ ∃ i ∈ e, i.val < k

end Thresholds.Multi

