import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOneStandard

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The simple right operator at the identity. -/
theorem actRight_one (i : B) : actRight cs i (standard 1) = standard (cs.simple i) := by
  simpa using (simple_action cs i 1).2

end BMSZ.Counting.Hecke
