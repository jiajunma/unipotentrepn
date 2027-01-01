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

/-- Killing a vector is preserved under left multiplication in the span. -/
theorem principal_column_annihilates (S : Representation ℂ G Z) (a : MonoidAlgebra ℂ G) (z : Z)
    (hz : S.asAlgebraHom a z = 0) (y : MonoidAlgebra ℂ G) (hy : y ∈ leftColumnSpan a) :
    S.asAlgebraHom y z = 0 := by
  rw [left_column_span_eq_range] at hy
  obtain ⟨x, hx⟩ := hy
  rw [← hx]
  change S.asAlgebraHom (x * a) z = 0
  rw [map_mul, Module.End.mul_apply, hz, map_zero]

end BMSZ.Counting.JInduction
