import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.Specht.StripAverage
import CombUnipotent.JInduction.Central
import CombUnipotent.CountingProof.HOneFMean
import CombUnipotent.CountingProof.HOneQRight
import CombUnipotent.CountingProof.HOneQFormula
import CombUnipotent.CountingProof.HOneUMean
import CombUnipotent.CountingProof.HOneUOther
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Outside the supporting double cell the multiplicity vanishes. -/
theorem cellMultiplicity_outside [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] (i : W) (hi : regularDiagonal d X i ≠ 0) (o : W) (ho : o ∉ regularCell d i) : cellMultiplicity d o X = 0 := by
  have h : (cellMultiplicity d o X : ℂ) = 0 := by
    rw [cellMultiplicity_diagonal]
    have hs : ∑ j : W, (if j ∈ regularCell d o then regularDiagonal d X j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact regularDiagonal_other d X i hi o ho j
    rw [hs, mul_zero]
  exact_mod_cast h

end BMSZ.Counting.Hecke
