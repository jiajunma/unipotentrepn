import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- The normalization cancels the projection scalar. -/
theorem block_scalar_cancel (n r m : ℂ) (hn : n ≠ 0) (hr : r ≠ 0) (hm : m ≠ 0) :
    m / (n*r) * (n*r / m) = 1 := by
  have hnr : n * r ≠ 0 := mul_ne_zero hn hr
  field_simp [hnr, hn, hr, hm] <;> ring

end BMSZ.Counting.JInduction
