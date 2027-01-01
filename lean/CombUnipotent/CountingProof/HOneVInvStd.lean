import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneRBasis

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Index inversion fixes a simple standard vector. -/
theorem invertIndex_simple (cs : CoxeterSystem M W) (i : B) :
    invertIndex W (standard (cs.simple i)) = standard (cs.simple i) := by
  rw [invertIndex_standard, cs.inv_simple]

end BMSZ.Counting.Hecke
