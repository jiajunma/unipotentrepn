import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUDimension
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- The degree of an irreducible character is nonzero. -/
theorem irreducible_character_one_ne [Fintype W] [FiniteDimensional ℂ V] (X : Representation ℂ W V) [X.IsIrreducible] : X.character 1 ≠ 0 := by
  rw [Representation.char_one]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (irreducible_dimension_pos X))

end BMSZ.Counting.Hecke
