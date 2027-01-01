import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOnePLeftOne
import CombUnipotent.CountingProof.HOneBarLeft
import CombUnipotent.CountingProof.HOneBarOne

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Bar of a simple standard vector. -/
theorem bar_simple_standard (i : B) : bar cs (standard (cs.simple i)) = standard (cs.simple i) - parameter • standard (1 : W) := by
  rw [← actLeft_one cs i]
  rw [bar_left cs i, bar_one cs]
  unfold OAI.KLInvariance.Hecke.leftInv actLeft
  rfl

end BMSZ.Counting.Hecke
