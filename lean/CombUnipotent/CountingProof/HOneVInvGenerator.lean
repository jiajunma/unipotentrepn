import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVInvColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Inversion fixes the simple canonical column. -/
theorem canonical_inverse_simple (i : B) : invertIndex W (canonical cs (cs.simple i)) = canonical cs (cs.simple i) := by
  rw [canonical_inverse cs, cs.inv_simple i]

end BMSZ.Counting.Hecke
