import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneVSub
import CombUnipotent.CountingProof.HOneVZero

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Strict powers are closed under negation. -/
theorem strictPowers_neg {p : Scalars} (hp : StrictPowers p) : StrictPowers (-p) := by
  simpa only [zero_sub] using strictPowers_sub strictPowers_zero hp

end BMSZ.Counting.Hecke
