import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.Specht.StripAverage
import CombUnipotent.JInduction.Central
import CombUnipotent.CountingProof.HOneFMean
import CombUnipotent.CountingProof.HOneQRight
import CombUnipotent.CountingProof.HOneQFormula
import CombUnipotent.CountingProof.HOneUSumTrace
import CombUnipotent.CountingProof.HOneURestrict
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- The occurrence multiplicity equals the normalized sum on one double cell. -/
theorem cellMultiplicity_diagonal [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) (o : W) : (cellMultiplicity d o X : ℂ) = (Nat.card W : ℂ)⁻¹ * ∑ i : W, if i ∈ regularCell d o then regularDiagonal d X i else 0 := by
  rw [cellMultiplicity_mean, Wreath.mean_eq, rightCell_weighted_sum]
  simp_rw [rightDiagonal_weight]

end BMSZ.Counting.Hecke
