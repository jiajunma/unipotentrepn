import CombUnipotent.JInduction.JQuotApply
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- A factorization determines the restriction for every choice of the two splittings. -/
theorem supported_choice (P : Representation ℂ G V) (i : Z →ₗ[ℂ] V) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (hp : ∀ z, p (i z) = z) (hf : ∀ y, q (f y) = y) (r : MonoidAlgebra ℂ G) (T : U →ₗ[ℂ] Z) (h : ∀ x, P.asAlgebraHom r x = i (T (q x))) : supportedRestriction P p f r = T := by
  apply LinearMap.ext
  intro y
  rw [supported_restriction_apply, h, hf, hp]

end BMSZ.Counting.JInduction
