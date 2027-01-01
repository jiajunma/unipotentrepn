import CombUnipotent.CountingProof.HOneVExists
import CombUnipotent.CountingProof.HeckeProduct
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The column family and the right correction in formula (H)

The column for an index is selected from the proved existence theorem.
Its uniqueness and its multiplication formulas are checked separately.
-/

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A bar-fixed column in the normalization with strict positive powers. -/
def canonical (x : W) : Regular W :=
  Classical.choose (canonical_exists cs x)

/-- Right descent indices in the lower set of the original index. -/
def rightDescentSet (i : B) (x : W) : Finset W :=
  (lowerFinset cs x).filter fun z => cs.length (z * cs.simple i) < cs.length z

/-- The right correction term in the ascent line of (H). -/
def rightCorrection (i : B) (x : W) : Regular W :=
  ∑ z ∈ rightDescentSet cs i x, (canonical cs x z).coeff 1 • canonical cs z

end BMSZ.Counting.Hecke
