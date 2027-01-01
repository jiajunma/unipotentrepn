import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVInvColumn
import CombUnipotent.CountingProof.HOneVInvEntry

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Each correction term transforms with its index. -/
theorem inverse_correction_term (x z : W) :
    invertIndex W ((canonical cs x z).coeff 1 • canonical cs z) =
      (canonical cs x⁻¹ z⁻¹).coeff 1 • canonical cs z⁻¹ := by
  have hcoeff : (canonical cs x z).coeff 1 =
      (canonical cs x⁻¹ z⁻¹).coeff 1 := by
    rw [canonical_inverse_entry cs x z]
  rw [map_zsmul, canonical_inverse cs z, hcoeff]

end BMSZ.Counting.Hecke
