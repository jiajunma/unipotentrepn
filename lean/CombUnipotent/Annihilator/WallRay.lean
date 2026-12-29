import CombUnipotent.Annihilator.FullWeights
import CombUnipotent.Annihilator.Auxiliary
import CombUnipotent.Annihilator.RootGeometry
import CombUnipotent.Annihilator.Generators

/-! # An integral direction parallel to orbit differences
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots) (z : B.Weight) [Fintype (R.integralGroup z)]

/-- An integral displacement that scales every difference on the integral orbit. -/
def orbitDirection : B.Weight :=
  Fintype.card (R.integralGroup z) • z - ∑ w : R.integralGroup z, w.val.val z

end BMSZ.Counting.Continuation.AV.Flag.Roots
