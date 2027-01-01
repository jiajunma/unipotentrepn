import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The matrix at the identity. -/
theorem orbit_matrix_one [Fintype I] [DecidableEq I] (D : K →* (V ≃ₗᵢ[ℂ] V)) (b : OrthonormalBasis I ℂ V) : (LinearMap.toMatrix b.toBasis b.toBasis (D 1).toLinearEquiv.toLinearMap) = 1 := by
  rw [map_one D]
  exact LinearMap.toMatrix_id b.toBasis

end BMSZ.Theory.Paper.JAMS
