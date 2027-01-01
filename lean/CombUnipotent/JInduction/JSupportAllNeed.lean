import CombUnipotent.JInduction.JSupportIff
import CombUnipotent.JInduction.JSupportDetect
import CombUnipotent.JInduction.JSupportModel
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- Support for all columns forces the row map to kill the common kernel. -/
theorem matrix_lift_all_necessary [Fintype G] [FiniteDimensional ℂ Z] [Fintype ι] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (c : ι → MonoidAlgebra ℂ G) (b : Z →ₗ[ℂ] U) (hm : (∀ T : U →ₗ[ℂ] Z, matrixLift S (T.comp b) ∈ (⨆ j : ι, leftColumnSpan (c j)))) : ∀ z : Z, (∀ j, S.asAlgebraHom (c j) z = 0) → b z = 0 := by
  intro z hz
  apply column_map_zero b z
  intro T
  simpa only [LinearMap.comp_apply] using
    (matrix_lift_support_iff S hS c (T.comp b)).mp (hm T) z hz

end BMSZ.Counting.JInduction
