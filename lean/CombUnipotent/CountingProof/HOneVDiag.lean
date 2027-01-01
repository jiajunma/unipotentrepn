import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVSpec

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Each column has leading coefficient one. -/
theorem canonical_diagonal (x : W) : canonical cs x x = 1 := by
  exact (canonical_spec cs x).2.1

end BMSZ.Counting.Hecke
