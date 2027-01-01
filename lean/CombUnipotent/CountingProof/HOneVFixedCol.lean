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

/-- Each column is fixed by the semilinear bar. -/
theorem canonical_fixed (x : W) : bar cs (canonical cs x) = canonical cs x := by
  exact (canonical_spec cs x).1

end BMSZ.Counting.Hecke
