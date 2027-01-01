import CombUnipotent.JInduction.JSupportNecessary
import CombUnipotent.JInduction.JSupportProduct
import CombUnipotent.JInduction.JSupportMember
import CombUnipotent.JInduction.JSupportModel
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- The common kernel characterizes support of the normalized lift. -/
theorem matrix_lift_support_iff [Fintype G] [FiniteDimensional ℂ Z] [Fintype ι] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (c : ι → MonoidAlgebra ℂ G) (B : Module.End ℂ Z) : matrixLift S B ∈ (⨆ j : ι, leftColumnSpan (c j)) ↔ ∀ z : Z, (∀ j, S.asAlgebraHom (c j) z = 0) → B z = 0 := by
  constructor
  · exact matrix_lift_kills_common_kernel S hS c B
  · intro h
    obtain ⟨A, hA⟩ := matrix_lift_kernel_expression S c B h
    rw [hA]
    exact column_family_sum_mem c (fun j => matrixLift S (A j))

end BMSZ.Counting.JInduction
