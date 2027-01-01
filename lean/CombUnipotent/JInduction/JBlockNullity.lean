import CombUnipotent.JInduction.JBlockSourceRank
import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Rank and nullity for the induced matrix block. -/
theorem block_kernel_add [Fintype C] [FiniteDimensional ℂ U] [FiniteDimensional ℂ Z] (F : (C → Module.End ℂ U) →ₗ[ℂ] (U →ₗ[ℂ] Z)) (hf : Function.Surjective F) : finrank ℂ U * finrank ℂ Z + finrank ℂ (LinearMap.ker F) = Fintype.card C * finrank ℂ U ^ 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker F
  rw [LinearMap.range_eq_top.mpr hf] at h
  simpa [Module.finrank_linearMap, block_source_dimension] using h

end BMSZ.Counting.JInduction
