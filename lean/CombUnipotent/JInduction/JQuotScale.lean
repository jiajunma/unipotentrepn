import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- A scalar multiple of a factored action has the corresponding factorization. -/
theorem supported_factor_smul (P : Representation ℂ G V) (i : Z →ₗ[ℂ] V) (p : V →ₗ[ℂ] Z) (f : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (x : V) (r : MonoidAlgebra ℂ G) (hr : P.asAlgebraHom r x = i (supportedRestriction P p f r (q x))) (a : ℂ) : P.asAlgebraHom (a • r) x = i (supportedRestriction P p f (a • r) (q x)) := by
  simp only [map_smul, LinearMap.smul_apply, hr]

end BMSZ.Counting.JInduction
