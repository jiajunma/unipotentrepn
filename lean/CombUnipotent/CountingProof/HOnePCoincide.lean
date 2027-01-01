import CombUnipotent.CountingProof.HOnePCell
import CombUnipotent.CountingProof.HOneUEquality
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Any two occurrences of one irreducible give the same span. -/
theorem principalSpan_of_occurrences [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] (i : W) (hi : cellMultiplicity d i X ≠ 0) (j : W) (hj : cellMultiplicity d j X ≠ 0) : principalSpan d j = principalSpan d i := by
  rw [principalSpan_eq_iff d i j, regularCell_of_occurrence d X i hi]
  exact hj

end BMSZ.Counting.Hecke
