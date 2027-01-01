import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOnePStar
import CombUnipotent.CountingProof.HOneVInvGenerator
import CombUnipotent.CountingProof.HOneVInvColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Right multiplication from the inverted left product. -/
theorem canonical_flip (i : B) (x : W) : product cs (canonical cs x) (canonical cs (cs.simple i)) = invertIndex W (product cs (canonical cs (cs.simple i)) (canonical cs x⁻¹)) := by
  rw [invertIndex_product, canonical_inverse cs (x⁻¹), canonical_inverse_simple cs i, inv_inv]

end BMSZ.Counting.Hecke
