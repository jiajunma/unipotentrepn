import CombUnipotent.JInduction.JTensorModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath
open scoped Classical TensorProduct MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The two actions on an operator with inverse on the right. -/
theorem biOperators_apply (S : Representation ℂ G Z) (A : Representation ℂ H U) (d : G × H) (T : U →ₗ[ℂ] Z) (u : U) : biOperators S A d T u = S d.1 (T (A d.2⁻¹ u)) := by simp [biOperators, Representation.linHom]

end BMSZ.Counting.JInduction
