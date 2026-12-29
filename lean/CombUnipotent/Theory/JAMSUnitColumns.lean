import CombUnipotent.Theory.JAMSQuaternionProduct
import CombUnipotent.Theory.JAMSColumnBijections
import CombUnipotent.Theory.JAMSRealPaths
import CombUnipotent.Theory.GoodOscillatorChart

/-! # Real-linear column maps for the two general linear groups -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact BMSZ.Theory.GoodOscillator
open Filter Topology
open scoped Matrix.Norms.Operator

/-- The real column action on the underlying matrix algebra. -/
def realMatrixColumns (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Mat n where
  toFun := realColumns
  map_add' := real_columns_add
  map_smul' t x := real_columns_smul t x

/-- The real-linear extension of the specified quaternionic matrix action. -/
def quaternionMatrixColumns (n : ℕ) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] Mat (n+n) where
  toFun := quaternionColumns
  map_add' := quaternion_columns_add
  map_smul' t x := quaternion_columns_smul t x

end BMSZ.Theory.Paper.JAMS.Family
