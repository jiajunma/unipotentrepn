import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Dimension and order factors cancel with the trace scalar. -/
theorem matrix_lift_scalar_cancel (n d z : ℂ) (hn : n ≠ 0) (hd : d ≠ 0) : n / d * (d * z / n) = z := by
  field_simp [hn, hd] <;> ring

end BMSZ.Counting.JInduction
