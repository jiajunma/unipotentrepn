import CombUnipotent.Unitary.UFMatrixDouble
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- The inner sum of the tensor evaluation factors. -/
theorem matrix_test_tensor_inner [Fintype I] [Fintype J] (A : Matrix I I ℂ) (B : Matrix J J ℂ) (v : I → ℂ) (w : J → ℂ) (i : I) (j : J) :
    (∑ p : I × J, (A ⊗ₖ B) (i,j) p * (v p.1 * w p.2)) =
      (∑ r : I, A i r * v r) * (∑ s : J, B j s * w s) := by
  rw [← matrix_product_sum (fun r => A i r * v r) (fun s => B j s * w s)]
  refine Finset.sum_congr rfl ?_
  rintro ⟨r, s⟩ _
  rw [Matrix.kronecker_apply]
  ring

end BMSZ.Theory.Paper.JAMS
