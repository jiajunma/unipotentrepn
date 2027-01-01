import CombUnipotent.CountingProof.HeckeAction

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {W : Type v}

/-- Coefficient inversion preserves zero. -/
theorem invertCoeffs_zero : invertCoeffs (0 : Regular W) = (0 : Regular W) := by
  ext w
  simp [invertCoeffs]

end BMSZ.Counting.Hecke
