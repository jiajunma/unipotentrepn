import CombUnipotent.CountingProof.HOneAmbCopies
import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- The number of cosets is positive. -/
theorem ambient_card_pos [Fintype C] (e : C × H ≃ G) : 0 < Fintype.card C := by
  haveI : Nonempty C := ambient_copy_nonempty e
  exact Fintype.card_pos

end BMSZ.Counting.Hecke
