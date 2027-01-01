import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- A left translation changes just the column. -/
theorem row_lift_left [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (p : Z →ₗ[ℂ] ℂ) (w : Z) (x : G) : MonoidAlgebra.single x (1 : ℂ) * rowLift S p w = rowLift S p (S x w) := by
  unfold rowLift
  rw [matrix_lift_left]
  refine congrArg (matrixLift S) ?_
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul]

end BMSZ.Counting.JInduction
