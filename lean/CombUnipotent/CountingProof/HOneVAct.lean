import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The shifted generator on a vector. -/
theorem shifted_apply (i : B) (f : Regular W) :
    shifted cs i f = actLeft cs i f + (LaurentPolynomial.T 1 : Scalars) • f := by
  change (actLeft cs i + (LaurentPolynomial.T 1 : Scalars) •
      (1 : Module.End Scalars (Regular W))) f =
    actLeft cs i f + (LaurentPolynomial.T 1 : Scalars) • f
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rfl

end BMSZ.Counting.Hecke
