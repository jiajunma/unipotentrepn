import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVPositive
import CombUnipotent.CountingProof.HOnePInvCoeff

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The inverted column remains strict off its diagonal. -/
theorem invertIndex_column_strict (x z : W) (hz : z ≠ x⁻¹) : StrictPowers (invertIndex W (canonical cs x) z) := by
  rw [invertIndex_coeff]
  apply canonical_strict cs x z⁻¹
  intro h
  apply hz
  simpa using congrArg (fun w : W => w⁻¹) h

end BMSZ.Counting.Hecke
