import CombUnipotent.CountingProof.HeckeAction

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Commuting left and right simple operators. -/
theorem left_right (i j : B) :
    Commute (actLeft cs i) (actRight cs j) := by
  simpa only [actLeft, actRight] using
    (OAI.KLInvariance.Hecke.left_right_commute cs parameter i j)

end BMSZ.Counting.Hecke
