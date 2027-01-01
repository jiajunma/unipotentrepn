import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneParameter

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Coefficient inversion changes the parameter of the left action. -/
theorem invertCoeffs_left (i : B) (v : Regular W) :
    invertCoeffs (OAI.KLInvariance.Hecke.left cs parameter i v) =
      OAI.KLInvariance.Hecke.left cs (-parameter) i (invertCoeffs v) := by
  apply Finsupp.ext
  intro x
  simp only [invertCoeffs, Finsupp.mapRange_apply, OAI.KLInvariance.Hecke.left_coeff]
  split_ifs <;> simp [map_add, map_mul, parameter_invert]

end BMSZ.Counting.Hecke
