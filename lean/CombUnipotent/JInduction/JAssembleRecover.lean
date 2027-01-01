import CombUnipotent.JInduction.JMatrixCoeff
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Recover an ambient matrix lift from its coefficients. -/
theorem matrix_lift_recover [Fintype G] [FiniteDimensional ℂ Z]
    (S : Representation ℂ G Z) (L : Module.End ℂ Z) :
    (∑ g : G, (matrixLift S L).coeff g • (MonoidAlgebra.single g (1 : ℂ))) =
      matrixLift S L := by
  simp only [matrix_lift_coeff]
  rfl

end BMSZ.Counting.JInduction
