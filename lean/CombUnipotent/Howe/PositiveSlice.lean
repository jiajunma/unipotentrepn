import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import CombUnipotent.Analysis.PositiveForm

/-! # The dual of an algebraic subspace in the positive quotient of JAMS 10.9 -/

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module

variable {X : Type} [AddCommGroup X] [Module ℂ X]

/-- Restrict both arguments of the given form, keeping conjugate linearity on the left. -/
def slice (B : Analysis.Positive.Form X) (S : Submodule ℂ X) : S →ₗ⋆[ℂ] Dual ℂ S :=
  ((B.comp S.subtype).flip.comp S.subtype).flip

end BMSZ.AC.PositiveQuotient
