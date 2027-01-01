import CombUnipotent.CountingProof.HeckeAction

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {W : Type v}

/-- Coefficient inversion fixes every standard vector. -/
theorem invertCoeffs_standard (w : W) : invertCoeffs (standard w) = standard w := by
  ext x
  by_cases h : x = w
  · subst x
    simp [invertCoeffs, standard, OAI.KLInvariance.Hecke.basis, Finsupp.mapRange_apply]
  · have h' : w ≠ x := Ne.symm h
    simp [invertCoeffs, standard, OAI.KLInvariance.Hecke.basis, Finsupp.mapRange_apply, h, h']

end BMSZ.Counting.Hecke
