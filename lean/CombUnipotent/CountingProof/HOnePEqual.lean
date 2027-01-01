import CombUnipotent.CountingProof.HOnePOrder
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- The equivalence relation is equality of subspaces. -/
theorem right_mutual_iff [Fintype W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ U]
    (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible]
    (Y : Representation ℂ W U) [Y.IsIrreducible] :
    (ConstituentOrder d X Y ∧ ConstituentOrder d Y X) ↔
      rightSpan d X = rightSpan d Y := by
  constructor
  · rintro ⟨hXY, hYX⟩
    exact le_antisymm ((right_order_iff d Y X).mp hYX)
      ((right_order_iff d X Y).mp hXY)
  · intro h
    constructor
    · exact (right_order_iff d X Y).mpr (le_of_eq h.symm)
    · exact (right_order_iff d Y X).mpr (le_of_eq h)

end BMSZ.Counting.Hecke
