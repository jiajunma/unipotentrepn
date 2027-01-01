import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- A scalar multiple is obtained by scaling the row. -/
theorem matrix_test_scale [Fintype I] (A : Matrix I I ℂ) (a v : I → ℂ) (z : ℂ) : matrixTest (fun i => z * a i) A v = z * matrixTest a A v := by
  simp only [matrixTest, Finset.mul_sum, mul_assoc]

end BMSZ.Theory.Paper.JAMS
