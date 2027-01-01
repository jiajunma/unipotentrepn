import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneCAdd

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The H1 bar is additive. -/
theorem bar_add (f g : Regular W) : bar cs (f + g) = bar cs f + bar cs g := by
  unfold bar
  rw [invertCoeffs_add]
  exact (OAI.KLInvariance.Hecke.barLinear cs parameter).map_add _ _

end BMSZ.Counting.Hecke
