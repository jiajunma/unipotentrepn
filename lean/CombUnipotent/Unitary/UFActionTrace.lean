import CombUnipotent.Unitary.UFActionAction
import CombUnipotent.Unitary.UFMatrixDiagonal
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The trace is a continuous finite coefficient. -/
theorem orbit_trace_coefficient [Fintype I] [DecidableEq I] (D : K →* (V ≃ₗᵢ[ℂ] V)) (b : OrthonormalBasis I ℂ V) (hc : ∀ i, Continuous (fun k : K => D k (b i))) : finiteUnitaryCoefficient (fun k : K => LinearMap.trace ℂ V (D k).toLinearEquiv.toLinearMap) := by
  have h := finite_coefficient_trace
    (fun k : K => LinearMap.toMatrix b.toBasis b.toBasis (D k).toLinearEquiv.toLinearMap)
    (orbit_unitary_matrix D b hc)
  have heq :
      (fun k : K => Matrix.trace
        (LinearMap.toMatrix b.toBasis b.toBasis (D k).toLinearEquiv.toLinearMap)) =
      (fun k : K => LinearMap.trace ℂ V (D k).toLinearEquiv.toLinearMap) := by
    funext k
    exact (LinearMap.trace_eq_matrix_trace ℂ b.toBasis
      (D k).toLinearEquiv.toLinearMap).symm
  exact heq ▸ h

end BMSZ.Theory.Paper.JAMS
