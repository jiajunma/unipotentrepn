import CombUnipotent.Theory.JAMSSkewDifference

/-! # The unnormalized linear projection onto the matrix Lie algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Twice the projection to the form-preserving Lie algebra. -/
def matrixSkew {f : Family} {n : ℕ} (hc : classicalSize f n) : Mat n →ₗ[ℂ] f.Lie n where
  toFun A := ⟨skewDifference f A, skew_difference_mem hc A⟩
  map_add' A B := Subtype.ext (skew_difference_add f A B)
  map_smul' z A := Subtype.ext (skew_difference_smul f z A)

end BMSZ.Theory.Paper.JAMS.Family
