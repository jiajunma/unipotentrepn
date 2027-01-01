import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- Conjugation of a matrix coefficient conjugates its three inputs. -/
theorem matrix_test_conj [Fintype I] (A : Matrix I I ℂ) (a v : I → ℂ) :
    matrixTest (fun i => conj (a i)) (A.map (conj : ℂ →+* ℂ)) (fun i => conj (v i)) =
      conj (matrixTest a A v) := by
  simp only [matrixTest, map_sum, map_mul, Matrix.map_apply]

end BMSZ.Theory.Paper.JAMS
