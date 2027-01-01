import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- Direct sums realize sums of the two row evaluations. -/
theorem matrix_test_sum [Fintype I] [Fintype J] (A : Matrix I I ℂ) (B : Matrix J J ℂ) (a v : I → ℂ) (b w : J → ℂ) : matrixTest (Sum.elim a b) (Matrix.fromBlocks A 0 0 B) (Sum.elim v w) = matrixTest a A v + matrixTest b B w := by simp [matrixTest, Fintype.sum_sum_type]

end BMSZ.Theory.Paper.JAMS
