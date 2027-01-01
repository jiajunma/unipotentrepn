import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDCases
import CombUnipotent.CountingProof.HOneDStrictNeg

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Length signs preserve strict powers. -/
theorem strictPowers_sign (z : W) {p : Scalars} (hp : StrictPowers p) : StrictPowers (lengthSign cs z * p) := by
  rcases lengthSign_cases cs z with h | h
  · rw [h, one_mul]
    exact hp
  · rw [h, neg_one_mul]
    exact strictPowers_neg hp

end BMSZ.Counting.Hecke
