import CombUnipotent.JInduction.JSupportAllNeed
import CombUnipotent.JInduction.JSupportAllGive
import CombUnipotent.JInduction.JSupportModel
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- Uniform support amounts to the common kernel test on the row map. -/
theorem matrix_lift_all_support_iff [Fintype G] [FiniteDimensional ℂ Z] [Fintype ι] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (c : ι → MonoidAlgebra ℂ G) (b : Z →ₗ[ℂ] U) : (∀ T : U →ₗ[ℂ] Z, matrixLift S (T.comp b) ∈ (⨆ j : ι, leftColumnSpan (c j))) ↔ ∀ z : Z, (∀ j, S.asAlgebraHom (c j) z = 0) → b z = 0 := by
  exact ⟨matrix_lift_all_necessary S hS c b, matrix_lift_all_sufficient S hS c b⟩

end BMSZ.Counting.JInduction
