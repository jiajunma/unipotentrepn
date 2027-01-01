import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- The chosen two coordinates multiply to the translate. -/
theorem block_coordinate (e : C × H ≃ G) (g : G) (c : C) :
    g * e (c,1) = e (blockDest e g c, blockEntry e g c) := by
  unfold blockDest blockEntry
  exact (e.apply_symm_apply (g * e (c, 1))).symm

end BMSZ.Counting.JInduction
