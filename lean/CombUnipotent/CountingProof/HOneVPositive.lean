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

/-- Strict powers off the diagonal. -/
theorem canonical_strict (x z : W) (h : z ≠ x) : StrictPowers (canonical cs x z) := by
  exact (canonical_spec cs x).2.2.2 z h

end BMSZ.Counting.Hecke
