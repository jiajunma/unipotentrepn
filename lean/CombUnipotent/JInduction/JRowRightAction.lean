import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- A right translation changes just the linear row. -/
theorem row_lift_right [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (p : Z →ₗ[ℂ] ℂ) (w : Z) (x : G) : rowLift S p w * MonoidAlgebra.single x (1 : ℂ) = rowLift S (p.comp (S x)) w := by
  have h : (p.smulRight w).comp (S x) = (p.comp (S x)).smulRight w := by
    ext z
    rfl
  simp only [rowLift]
  rw [matrix_lift_right S (p.smulRight w) x, h]

end BMSZ.Counting.JInduction
