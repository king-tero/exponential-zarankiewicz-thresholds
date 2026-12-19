import Thresholds.FibreProjection
import Thresholds.CutTrace
import Thresholds.CutComponents
import Thresholds.Bounds

/-! The three families in the order in which the equations are exposed. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Thresholds.Geo
open MvPolynomial Thresholds.Clean

abbrev Aux (K : Type*) [Field K] (B R w : ℕ) :=
  ↥(polyC K (R+w) B)
abbrev MainEq (K : Type*) [Field K] (B R w : ℕ) :=
  ↥(polyH K B (Fin.natAdd R : Fin w → Fin (R+w)))
abbrev TermEq (K : Type*) [Field K] (B R w T i : ℕ) :=
  ↥(polyT K (R+w) B (terminalDegree T (w-i)))

variable {K : Type*} [Field K] {B R w N P T : ℕ} (L : Type*) [Field L] [Algebra K L]

def auxForm (_ : ℕ) (f : Aux K B R w) : Poly L R B :=
  map (algebraMap K L) (lead K R w B 5 f.val)

def mainForm (_ : ℕ) (f : MainEq K B R w) : Poly L R B :=
  map (algebraMap K L) (lead K R w B 6 f.val)

def mainPoly (_ : ℕ) (f : MainEq K B R w) : Poly L (R+w) B :=
  map (algebraMap K L) f.val

def termPoly (i : ℕ) (f : TermEq K B R w T i) : Poly L (R+w) B :=
  map (algebraMap K L) f.val

def cone (c : Fin P → Aux K B R w) : Ideal (Poly L R B) :=
  Ideal.span (Set.range fun i : Fin P => auxForm L i (c i))

def initial (c : Fin P → Aux K B R w) : Ideal (Poly L (R+w) B) :=
  Ideal.span (Set.range fun i => map (algebraMap K L) (c i).val)

def goodCone (N : ℕ) (c : Fin P → Aux K B R w) : Prop :=
  ∀ p ∈ (cone L c).minimalPrimes, dim p ≤ N

def smallCone (k : ℕ) (c : Fin P → Aux K B R w) (x : Fin N → MainEq K B R w) : Prop :=
  ∀ p ∈ (stage (cone L c) (mainForm L) x).minimalPrimes, dim p < k

end Thresholds.Geo

