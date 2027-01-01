import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneBarColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The identity column is fixed by bar. -/
theorem bar_one : bar cs (standard 1) = standard 1 := by rw [bar_standard cs 1, OAI.KLInvariance.Hecke.barBasis_one cs parameter]; rfl

end BMSZ.Counting.Hecke
