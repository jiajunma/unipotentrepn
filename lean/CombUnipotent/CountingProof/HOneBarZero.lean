import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneCZero

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Bar preserves zero. -/
theorem bar_zero (cs : CoxeterSystem M W) : bar cs (0 : Regular W) = 0 := by
  unfold bar
  rw [invertCoeffs_zero]
  exact map_zero _

end BMSZ.Counting.Hecke
