import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The column lift sends the chosen vector to its target. -/
theorem normalized_row_recovers [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (l : Z →ₗ[ℂ] ℂ) (v : Z) (w : Z) (hl : l v = 1) : S.asAlgebraHom (rowLift S l w) v = w := by
  change S.asAlgebraHom (matrixLift S (l.smulRight w)) v = w
  rw [matrix_lift_action S hS (l.smulRight w)]
  simp only [LinearMap.smulRight_apply, hl, one_smul]

end BMSZ.Counting.JInduction
