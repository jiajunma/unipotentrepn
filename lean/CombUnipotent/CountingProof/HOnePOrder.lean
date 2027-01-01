import CombUnipotent.CountingProof.HOnePNecessary
import CombUnipotent.CountingProof.HOnePSufficient
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- The two-sided comparison equals reverse inclusion on actual subspaces. -/
theorem right_order_iff [Fintype W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] (Y : Representation ℂ W U) [Y.IsIrreducible] : ConstituentOrder d X Y ↔ rightSpan d Y ≤ rightSpan d X := by
  constructor
  · intro h
    exact rightSpan_of_order d X Y h
  · intro h
    exact right_order_of_span d X Y h

end BMSZ.Counting.Hecke
