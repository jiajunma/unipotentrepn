import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneBarLeft

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The simple bar relation on vectors. -/
theorem bar_simple_vector (cs : CoxeterSystem M W) (i : B) (f : Regular W) : bar cs (actLeft cs i f) = actLeft cs i (bar cs f) - parameter • bar cs f := by
  rw [bar_left cs i f]
  rfl

end BMSZ.Counting.Hecke
