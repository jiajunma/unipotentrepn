import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVEqual
import CombUnipotent.CountingProof.HOneVBase

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The identity column. -/
theorem canonical_one : canonical cs (1 : W) = standard 1 := by
  exact canonical_eq_of_column cs (isColumn_one cs)

end BMSZ.Counting.Hecke
