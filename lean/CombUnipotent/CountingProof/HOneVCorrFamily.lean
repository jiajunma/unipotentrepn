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

/-- All correction indices have a column. -/
theorem canonical_on_descentSet (i : B) (x : W) : ∀ z ∈ descentSet cs i x, IsColumn cs z (canonical cs z) := by
  intro z hz
  exact canonical_spec cs z

end BMSZ.Counting.Hecke
