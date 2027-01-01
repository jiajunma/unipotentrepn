import CombUnipotent.CountingProof.HeckeAction

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Both simple matrices have the descent coefficient of H1. -/
theorem simple_action (i : B) (w : W) :
    actLeft cs i (standard w) = standard (cs.simple i * w) +
      (if cs.length (cs.simple i * w) < cs.length w then
        (T (-1) - T 1 : Scalars) • standard w else 0) ∧
    actRight cs i (standard w) = standard (w * cs.simple i) +
      (if cs.length (w * cs.simple i) < cs.length w then
        (T (-1) - T 1 : Scalars) • standard w else 0) := by
  exact ⟨OAI.KLInvariance.Hecke.left_basis cs (T (-1) - T 1 : Scalars) i w,
    OAI.KLInvariance.Hecke.right_basis cs (T (-1) - T 1 : Scalars) i w⟩

end BMSZ.Counting.Hecke
