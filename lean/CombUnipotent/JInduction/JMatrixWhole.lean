import CombUnipotent.CountingProof.WeylFibre

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Burnside surjectivity on the associated group algebra module. -/
theorem action_matrix_surjective [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) : Function.Surjective S.asAlgebraHom := by
  letI := hS
  exact IsSimpleModule.lsmul_surjective_of_isAlgClosed (A := MonoidAlgebra ℂ G) (V := S.asModule) ℂ

end BMSZ.Counting.JInduction
