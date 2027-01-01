import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneCLeft

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Semilinear inversion intertwines the left operator with its inverse. -/
theorem bar_left (i : B) (v : Regular W) :
    bar cs (actLeft cs i v) = OAI.KLInvariance.Hecke.leftInv cs parameter i (bar cs v) := by
  unfold bar actLeft
  rw [invertCoeffs_left]
  simpa only [Module.End.mul_apply] using
    congrArg (fun f : Module.End Scalars (Regular W) => f (invertCoeffs v))
      (OAI.KLInvariance.Hecke.barLinear_left cs parameter i)

end BMSZ.Counting.Hecke
