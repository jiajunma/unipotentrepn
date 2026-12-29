import CombUnipotent.Theory.JAMSColumnProducts

/-! # The quaternionic matrix action in the specified complex columns -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.MixedParameter
open scoped ComplexConjugate Matrix.Norms.Operator

theorem quaternion_columns_mul {n : ℕ} (x y : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    quaternionColumns (x * y) = quaternionColumns x * quaternionColumns y := by
  change quaternionBlocks ((x * y).map Scalar.first) ((x * y).map Scalar.second) =
    quaternionBlocks (x.map Scalar.first) (x.map Scalar.second) *
      quaternionBlocks (y.map Scalar.first) (y.map Scalar.second)
  rw [first_quaternion_matrix_mul, second_quaternion_matrix_mul, quaternion_blocks_mul]

end BMSZ.Theory.Paper.JAMS.Family
