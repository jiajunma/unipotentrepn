import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Normalize the subgroup coefficient to the ambient one. -/
theorem coset_normalization_product (c h r m : ℂ) (hc : c ≠ 0) (hh : h ≠ 0)
    (hr : r ≠ 0) : r / h * (m / (c * r)) = m / (c * h) := by
  field_simp [hc, hh, hr]

end BMSZ.Counting.JInduction
