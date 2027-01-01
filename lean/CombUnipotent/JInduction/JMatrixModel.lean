import CombUnipotent.JInduction.JProjectTranslate
import CombUnipotent.JInduction.JProjectDetermine
import CombUnipotent.JInduction.JProjectConjugate
import CombUnipotent.JInduction.JProjectSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The sum of the translates of a map under the action on the space of linear maps. -/
def rectangularSum [Fintype H] (S : Representation ℂ H U) (P : Representation ℂ H V)
    (B : U →ₗ[ℂ] V) : U →ₗ[ℂ] V :=
  ∑ h : H, linHom S P h B

/-- The group algebra element with the matrix coefficients of an endomorphism. -/
def matrixLift [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U)
    (A : Module.End ℂ U) : MonoidAlgebra ℂ H :=
  ∑ h : H, (((finrank ℂ U : ℂ) / (Fintype.card H : ℂ)) *
    LinearMap.trace ℂ U ((S h⁻¹).comp A)) • MonoidAlgebra.single h (1 : ℂ)

end BMSZ.Counting.JInduction
