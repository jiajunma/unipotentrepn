import CombUnipotent.CountingProof.HeckeAction

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {W : Type v}

/-- Additivity of coefficient inversion. -/
theorem invertCoeffs_add (f g : Regular W) :
    invertCoeffs (f + g) = invertCoeffs f + invertCoeffs g := by
  apply Finsupp.ext
  intro x
  simp only [invertCoeffs, Finsupp.mapRange_apply, Finsupp.add_apply]
  exact map_add (LaurentPolynomial.invert (R := ℤ)) (f x) (g x)

end BMSZ.Counting.Hecke
