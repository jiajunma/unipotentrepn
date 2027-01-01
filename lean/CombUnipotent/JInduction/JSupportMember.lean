import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JSupportModel
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- A sum of specified left multiples belongs to the supremum. -/
theorem column_family_sum_mem [Fintype ι] (c : ι → MonoidAlgebra ℂ G) (y : ι → MonoidAlgebra ℂ G) :
    (∑ j : ι, y j * c j) ∈ (⨆ j : ι, leftColumnSpan (c j)) := by
  classical
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.mem_iSup_of_mem j
  rw [left_column_span_eq_range]
  exact ⟨y j, rfl⟩

end BMSZ.Counting.JInduction
