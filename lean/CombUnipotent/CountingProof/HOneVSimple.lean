import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVAscentEq
import CombUnipotent.CountingProof.HOneVSimpleRise
import CombUnipotent.CountingProof.HOneVIdCorrection
import CombUnipotent.CountingProof.HOneVIdentity
import CombUnipotent.CountingProof.HOneVAct
import CombUnipotent.CountingProof.HOnePLeftOne

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The canonical column for a simple reflection. -/
theorem canonical_simple (i : B) : canonical cs (cs.simple i) = standard (cs.simple i) + (LaurentPolynomial.T 1 : Scalars) • standard (1 : W) := by
  have h := canonical_raised cs i 1 (simple_raises_one cs i)
  rw [mul_one, correction_one, sub_zero, canonical_one, shifted_apply, actLeft_one] at h
  exact h

end BMSZ.Counting.Hecke
