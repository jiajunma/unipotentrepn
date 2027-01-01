import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Addition of normalized matrix lifts. -/
theorem matrix_lift_add [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z)
    (A : Module.End ℂ Z) (B : Module.End ℂ Z) :
    matrixLift S (A + B) = matrixLift S A + matrixLift S B := by
  ext g
  simp only [matrix_lift_coeff, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    LinearMap.comp_add, map_add, mul_add]

end BMSZ.Counting.JInduction
