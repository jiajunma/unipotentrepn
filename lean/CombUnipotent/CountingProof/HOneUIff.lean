import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUFull
import CombUnipotent.CountingProof.HOneUZero
import CombUnipotent.CountingProof.HOneUDimension
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Occurrence is equivalent to membership in the supporting double cell. -/
theorem cellMultiplicity_ne_iff [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] (i : W) (hi : regularDiagonal d X i ≠ 0) (o : W) : cellMultiplicity d o X ≠ 0 ↔ o ∈ regularCell d i := by
  constructor
  · intro h
    by_contra ho
    exact h (cellMultiplicity_outside d X i hi o ho)
  · intro ho
    rw [cellMultiplicity_full d X i hi o ho]
    exact_mod_cast (irreducible_dimension_pos X).ne'

end BMSZ.Counting.Hecke
