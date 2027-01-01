import CombUnipotent.Unitary.UFMatrixInner
import CombUnipotent.Unitary.UFMatrixDouble
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- The tensor product realizes the product of row evaluations. -/
theorem matrix_test_tensor [Fintype I] [Fintype J] (A : Matrix I I ℂ) (B : Matrix J J ℂ) (a v : I → ℂ) (b w : J → ℂ) : matrixTest (fun p : I × J => a p.1 * b p.2) (A ⊗ₖ B) (fun p : I × J => v p.1 * w p.2) = matrixTest a A v * matrixTest b B w := by
  classical
  unfold matrixTest
  rw [← matrix_product_sum (fun i => a i * (∑ r : I, A i r * v r))
    (fun j => b j * (∑ s : J, B j s * w s))]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i, j⟩ _
  rw [matrix_test_tensor_inner A B v w i j]
  ring

end BMSZ.Theory.Paper.JAMS
