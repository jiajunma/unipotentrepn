import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- Ambient factorization at a vector is closed under addition of group algebra elements. -/
theorem supported_factor_add (P : Representation ℂ G V) (i : Z →ₗ[ℂ] V) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (x : V) (r : MonoidAlgebra ℂ G) (s : MonoidAlgebra ℂ G) (hr : P.asAlgebraHom r x = i (supportedRestriction P p f r (q x))) (hs : P.asAlgebraHom s x = i (supportedRestriction P p f s (q x))) : P.asAlgebraHom (r + s) x = i (supportedRestriction P p f (r + s) (q x)) := by
  simp only [map_add, LinearMap.add_apply, hr, hs]

end BMSZ.Counting.JInduction
