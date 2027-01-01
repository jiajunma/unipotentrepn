import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDBarL
import CombUnipotent.CountingProof.HOneVDiff
import CombUnipotent.CountingProof.HOneBarScale
import CombUnipotent.CountingProof.HOneParameter

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Bar carries the inverse operator to the simple operator. -/
theorem bar_inverse_vector (i : B) (f : Regular W) : bar cs (actLeft cs i f - parameter • f) = actLeft cs i (bar cs f) := by
  rw [bar_sub, bar_simple_vector, bar_smul, parameter_invert, neg_smul]
  abel

end BMSZ.Counting.Hecke
