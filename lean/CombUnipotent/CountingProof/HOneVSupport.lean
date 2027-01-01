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

/-- Support of the canonical column. -/
theorem canonical_support (x z : W) (h : ¬ BruhatLE cs z x) : canonical cs x z = 0 := by
  exact (canonical_spec cs x).2.2.1 z h

end BMSZ.Counting.Hecke
