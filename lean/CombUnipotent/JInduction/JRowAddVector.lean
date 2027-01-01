import CombUnipotent.JInduction.JRowAdd
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Additivity in the column vector. -/
theorem row_lift_add [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (p : Z →ₗ[ℂ] ℂ) (w : Z) (v : Z) : rowLift S p (w + v) = rowLift S p w + rowLift S p v := by
  have h : p.smulRight (w + v) = p.smulRight w + p.smulRight v := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.smulRight_apply, LinearMap.add_apply, smul_add]
  unfold rowLift
  rw [h, matrix_lift_add]

end BMSZ.Counting.JInduction
