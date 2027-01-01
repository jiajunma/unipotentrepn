import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVEqual
import CombUnipotent.CountingProof.HOneVBarInv
import CombUnipotent.CountingProof.HOneVFixedCol
import CombUnipotent.CountingProof.HOneVDiag
import CombUnipotent.CountingProof.HOnePInvCoeff
import CombUnipotent.CountingProof.HOneVInvSupport
import CombUnipotent.CountingProof.HOneVInvStrict

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Canonical columns transform by index inversion. -/
theorem canonical_inverse (x : W) : invertIndex W (canonical cs x) = canonical cs x⁻¹ := by
  symm
  refine canonical_eq_of_column cs ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← invertIndex_bar, canonical_fixed]
  · rw [invertIndex_coeff, inv_inv, canonical_diagonal]
  · intro z hz
    exact invertIndex_column_support cs x z hz
  · intro z hz
    exact invertIndex_column_strict cs x z hz

end BMSZ.Counting.Hecke
