import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- The restriction is computed by one ambient evaluation. -/
theorem supported_restriction_apply (P : Representation ℂ G V) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (r : MonoidAlgebra ℂ G) (u : U) :
    supportedRestriction P p f r u = p (P.asAlgebraHom r (f u)) := by
  rfl

end BMSZ.Counting.JInduction
