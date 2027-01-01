import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Entries of the matrix in an orthonormal basis. -/
theorem orbit_matrix_entry [Fintype I] [DecidableEq I] (D : K →* (V ≃ₗᵢ[ℂ] V)) (b : OrthonormalBasis I ℂ V) (i j : I) (k : K) :
    (LinearMap.toMatrix b.toBasis b.toBasis (D k).toLinearEquiv.toLinearMap) i j = inner ℂ (b i) (D k (b j)) := by
  rw [LinearMap.toMatrix_apply]
  change b.toBasis.repr (D k (b j)) i = inner ℂ (b i) (D k (b j))
  rw [b.coe_toBasis_repr_apply, b.repr_apply_apply]

end BMSZ.Theory.Paper.JAMS
