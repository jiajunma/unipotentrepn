import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The product law in the fixed basis. -/
theorem orbit_matrix_mul [Fintype I] [DecidableEq I] (D : K →* (V ≃ₗᵢ[ℂ] V)) (b : OrthonormalBasis I ℂ V) (x y : K) :
    (LinearMap.toMatrix b.toBasis b.toBasis (D (x * y)).toLinearEquiv.toLinearMap) =
      (LinearMap.toMatrix b.toBasis b.toBasis (D x).toLinearEquiv.toLinearMap) *
        (LinearMap.toMatrix b.toBasis b.toBasis (D y).toLinearEquiv.toLinearMap) := by
  rw [map_mul]
  exact LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis
    (D x).toLinearEquiv.toLinearMap (D y).toLinearEquiv.toLinearMap

end BMSZ.Theory.Paper.JAMS
