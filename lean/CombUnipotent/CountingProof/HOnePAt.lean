import CombUnipotent.CountingProof.HOnePBound
import CombUnipotent.CountingProof.HOnePBelow
import CombUnipotent.CountingProof.HOnePCoincide
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- The principal span is independent of the occurrence of a simple. -/
theorem rightSpan_at [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] (i : W) (hi : cellMultiplicity d i X ≠ 0) : rightSpan d X = principalSpan d i := by
  apply le_antisymm
  · apply rightSpan_le d X
    intro j hj
    exact le_of_eq (principalSpan_of_occurrences d X i hi j hj)
  · exact principalSpan_le_rightSpan d X i hi

end BMSZ.Counting.Hecke
