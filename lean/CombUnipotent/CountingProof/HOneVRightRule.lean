import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVRightFlip
import CombUnipotent.CountingProof.HOneVLeftRule
import CombUnipotent.CountingProof.HOneVInvLength
import CombUnipotent.CountingProof.HOneVInvColumn
import CombUnipotent.CountingProof.HOneVInvCorr

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The right multiplication rule of H1. -/
theorem canonical_right (i : B) (x : W) :
    product cs (canonical cs x) (canonical cs (cs.simple i)) =
      if cs.length x < cs.length (x * cs.simple i) then
        canonical cs (x * cs.simple i) + rightCorrection cs i x
      else (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : Scalars) • canonical cs x := by
  rw [canonical_flip cs i x, canonical_left cs i x⁻¹, cs.length_inv x,
    left_length_inverse cs i x]
  by_cases h : cs.length x < cs.length (x * cs.simple i)
  · simp only [if_pos h]
    rw [map_add, canonical_inverse, inverse_correction, mul_inv_rev, inv_inv,
      cs.inv_simple i]
  · simp only [if_neg h]
    rw [map_smul, canonical_inverse, inv_inv]

end BMSZ.Counting.Hecke
