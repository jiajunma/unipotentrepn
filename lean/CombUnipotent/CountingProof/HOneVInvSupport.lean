import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVSupport
import CombUnipotent.CountingProof.HOnePInvCoeff
import CombUnipotent.CountingProof.HOneVInvLE

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The inverted column has the right support. -/
theorem invertIndex_column_support (x z : W) (hz : ¬ BruhatLE cs z x⁻¹) :
    invertIndex W (canonical cs x) z = 0 := by
  rw [invertIndex_coeff]
  apply canonical_support
  intro h
  apply hz
  simpa using bruhat_inverse cs h

end BMSZ.Counting.Hecke
