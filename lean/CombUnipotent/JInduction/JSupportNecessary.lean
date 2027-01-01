import CombUnipotent.JInduction.JSupportJoin
import CombUnipotent.JInduction.JSupportModel
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- Necessity of the common kernel test. -/
theorem matrix_lift_kills_common_kernel [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (c : ι → MonoidAlgebra ℂ G) (B : Module.End ℂ Z) (hm : matrixLift S B ∈ (⨆ j : ι, leftColumnSpan (c j))) : ∀ z : Z, (∀ j, S.asAlgebraHom (c j) z = 0) → B z = 0 := by
  intro z hz
  have h := joined_columns_annihilate S c z hz (matrixLift S B) hm
  rwa [matrix_lift_action S hS B] at h

end BMSZ.Counting.JInduction
