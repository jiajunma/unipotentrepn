import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Basis.Basic
import CombUnipotent.JInduction.JRowTranslate
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The span is the image of right multiplication. -/
theorem left_column_span_eq_range (c : MonoidAlgebra ℂ G) : leftColumnSpan c = LinearMap.range (LinearMap.mulRight ℂ c) := by
  unfold leftColumnSpan
  rw [LinearMap.range_eq_map, ← (MonoidAlgebra.basis G ℂ).span_eq,
    Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℂ)
  apply congrArg Set.range
  funext g
  rfl

end BMSZ.Counting.JInduction
