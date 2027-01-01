import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneCScale

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The H1 bar inverts the variable on scalars. -/
theorem bar_smul (c : Scalars) (f : Regular W) :
    bar cs (c • f) = LaurentPolynomial.invert c • bar cs f := by
  simp only [bar, invertCoeffs_smul, map_smul]

end BMSZ.Counting.Hecke
