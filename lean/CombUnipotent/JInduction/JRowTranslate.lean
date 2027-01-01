import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Each individual left translate belongs to its span. -/
theorem left_column_translate (c : MonoidAlgebra ℂ G) (x : G) : MonoidAlgebra.single x (1 : ℂ) * c ∈ leftColumnSpan c := by exact Submodule.subset_span ⟨x, rfl⟩

end BMSZ.Counting.JInduction
