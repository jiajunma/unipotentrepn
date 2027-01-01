import CombUnipotent.CountingProof.HeckeAction

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {W : Type v}

/-- Coefficient inversion twice. -/
theorem invertCoeffs_twice (f : Regular W) : invertCoeffs (invertCoeffs f) = f := by
  apply Finsupp.ext
  intro x
  simp only [invertCoeffs, Finsupp.mapRange_apply]
  exact LaurentPolynomial.involutive_invert (f x)

end BMSZ.Counting.Hecke
