import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- Finite product sums factor. -/
theorem matrix_product_sum [Fintype I] [Fintype J] (x : I → ℂ) (y : J → ℂ) :
    (∑ p : I × J, x p.1 * y p.2) = (∑ i : I, x i) * (∑ j : J, y j) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

end BMSZ.Theory.Paper.JAMS
