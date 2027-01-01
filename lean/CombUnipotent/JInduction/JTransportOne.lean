import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- Coordinates of the identity translate. -/
theorem block_coordinate_one (e : C × H ≃ G) (c : C) : blockDest e 1 c = c ∧ blockEntry e 1 c = 1 := by
  simp [blockDest, blockEntry]

end BMSZ.Counting.JInduction
