import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- The zero algebra element satisfies ambient factorization. -/
theorem supported_factor_zero (P : Representation ℂ G V) (i : Z →ₗ[ℂ] V) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (x : V) :
    P.asAlgebraHom (0 : MonoidAlgebra ℂ G) x = i (supportedRestriction P p f (0 : MonoidAlgebra ℂ G) (q x)) := by
  simp only [map_zero, LinearMap.zero_apply]

end BMSZ.Counting.JInduction
