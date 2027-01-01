import CombUnipotent.CountingProof.HOnePEqual
import CombUnipotent.CountingProof.HOnePCommon
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- A family consists of all types occurring in a common double cell. -/
theorem right_family_iff [Fintype W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] (Y : Representation ℂ W U) [Y.IsIrreducible] : (ConstituentOrder d X Y ∧ ConstituentOrder d Y X) ↔ ∃ i : W, cellMultiplicity d i X ≠ 0 ∧ cellMultiplicity d i Y ≠ 0 := by
  exact (right_mutual_iff d X Y).trans (right_common_iff d X Y)

end BMSZ.Counting.Hecke
