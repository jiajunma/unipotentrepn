import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Dimension of the family of square blocks. -/
theorem block_source_dimension (C₀ U₀ : Type) [Fintype C₀] [AddCommGroup U₀] [Module ℂ U₀] [FiniteDimensional ℂ U₀] :
    finrank ℂ (C₀ → Module.End ℂ U₀) = Fintype.card C₀ * finrank ℂ U₀ ^ 2 := by
  rw [Module.finrank_pi_fintype]
  simp [Module.End, Module.finrank_linearMap, pow_two]

end BMSZ.Counting.JInduction
