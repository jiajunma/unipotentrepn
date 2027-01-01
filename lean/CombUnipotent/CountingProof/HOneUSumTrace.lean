import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.Specht.StripAverage
import CombUnipotent.JInduction.Central
import CombUnipotent.CountingProof.HOneFMean
import CombUnipotent.CountingProof.HOneQRight
import CombUnipotent.CountingProof.HOneQFormula
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Replace the character by its diagonal sum and interchange the sums. -/
theorem rightCell_weighted_sum [Fintype W] [FiniteDimensional ℂ V]
    (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) (o : W) :
    (∑ g : W, (rightCell d o).character g * X.character g⁻¹) =
      ∑ i : W, ∑ g : W, rightDiagonal d o g i * X.character g⁻¹ := by
  simp_rw [rightCell_character, Finset.sum_mul]
  exact Finset.sum_comm

end BMSZ.Counting.Hecke
