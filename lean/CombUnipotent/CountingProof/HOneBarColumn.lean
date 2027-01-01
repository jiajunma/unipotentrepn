import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneCStandard

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The inverse column formula. -/
theorem bar_standard (w : W) :
    bar cs (standard w) = OAI.KLInvariance.Hecke.barBasis cs parameter w := by
  rw [bar, invertCoeffs_standard, standard]
  exact OAI.KLInvariance.Hecke.barLinear_basis cs parameter w

end BMSZ.Counting.Hecke
