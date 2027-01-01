import CombUnipotent.CountingProof.HeckeAction

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {W : Type v}

/-- Coefficient inversion is semilinear. -/
theorem invertCoeffs_smul (c : Scalars) (f : Regular W) :
    invertCoeffs (c • f) = LaurentPolynomial.invert c • invertCoeffs f := by
  ext x
  simp [invertCoeffs, smul_apply, smul_eq_mul, map_mul]

end BMSZ.Counting.Hecke
