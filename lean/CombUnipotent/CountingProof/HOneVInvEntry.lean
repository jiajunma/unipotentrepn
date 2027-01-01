import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVInvColumn
import CombUnipotent.CountingProof.HOnePInvCoeff

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Coefficients of corresponding inverse columns agree. -/
theorem canonical_inverse_entry (x z : W) : canonical cs (x⁻¹) (z⁻¹) = canonical cs x z := by
  rw [← canonical_inverse cs x, invertIndex_coeff, inv_inv]

end BMSZ.Counting.Hecke
