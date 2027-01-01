import CombUnipotent.JInduction.JSupportSplit
import CombUnipotent.JInduction.JSupportSum
import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- An explicit expansion in the original principal left ideals. -/
theorem matrix_lift_kernel_expression [Fintype G] [FiniteDimensional ℂ Z] [Fintype ι] (S : Representation ℂ G Z) (c : ι → MonoidAlgebra ℂ G) (B : Module.End ℂ Z) (hk : ∀ z : Z, (∀ j, S.asAlgebraHom (c j) z = 0) → B z = 0) : ∃ A : ι → Module.End ℂ Z, matrixLift S B = (∑ j : ι, matrixLift S (A j) * c j) := by
  obtain ⟨A, hb⟩ := column_action_factor_sum S c B hk
  exact ⟨A, matrix_lift_factor_sum_product S c B A hb⟩

end BMSZ.Counting.JInduction
