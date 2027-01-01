import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneParameter

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Coefficient inversion changes the parameter of the inverse left action. -/
theorem invertCoeffs_leftInv (i : B) (v : Regular W) :
    invertCoeffs (OAI.KLInvariance.Hecke.leftInv cs parameter i v) =
      OAI.KLInvariance.Hecke.leftInv cs (-parameter) i (invertCoeffs v) := by
  apply Finsupp.ext
  intro x
  simp only [invertCoeffs, Finsupp.mapRange_apply,
    OAI.KLInvariance.Hecke.leftInv_coeff]
  by_cases h : cs.length (cs.simple i * x) < cs.length x <;>
    simp [h, map_sub, map_mul, parameter_invert]

end BMSZ.Counting.Hecke
