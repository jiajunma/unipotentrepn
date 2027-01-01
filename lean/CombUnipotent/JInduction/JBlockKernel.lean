import CombUnipotent.JInduction.JBlockNullity
import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Dimension of the kernel as an exact natural difference. -/
theorem block_kernel_dimension [Fintype C] [FiniteDimensional ℂ U] [FiniteDimensional ℂ Z]
    (F : (C → Module.End ℂ U) →ₗ[ℂ] (U →ₗ[ℂ] Z)) (hf : Function.Surjective F) :
    finrank ℂ (LinearMap.ker F) =
      Fintype.card C * finrank ℂ U ^ 2 - finrank ℂ U * finrank ℂ Z := by
  have h := block_kernel_add F hf
  omega

end BMSZ.Counting.JInduction
