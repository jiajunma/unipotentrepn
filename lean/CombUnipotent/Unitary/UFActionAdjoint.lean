import CombUnipotent.Unitary.UFActionUnit
import CombUnipotent.Unitary.UFActionProduct
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The inverse matrix is the adjoint. -/
theorem orbit_matrix_adjoint [Fintype I] [DecidableEq I] (D : K →* (V ≃ₗᵢ[ℂ] V)) (b : OrthonormalBasis I ℂ V) (k : K) : (LinearMap.toMatrix b.toBasis b.toBasis (D k⁻¹).toLinearEquiv.toLinearMap) = (LinearMap.toMatrix b.toBasis b.toBasis (D k).toLinearEquiv.toLinearMap)ᴴ := by
  let A := LinearMap.toMatrix b.toBasis b.toBasis
    (D k).toLinearEquiv.toLinearMap
  let B := LinearMap.toMatrix b.toBasis b.toBasis
    (D k⁻¹).toLinearEquiv.toLinearMap
  have hA : A * Aᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp
      (LinearIsometryEquiv.toMatrix_mem_unitaryGroup (D k) b b)
    rw [Matrix.star_eq_conjTranspose] at h
    exact h
  have hB : B * A = 1 := by
    have hmul := (orbit_matrix_mul D b k⁻¹ k).symm
    rw [inv_mul_cancel, orbit_matrix_one] at hmul
    exact hmul
  exact left_inv_eq_right_inv hB hA

end BMSZ.Theory.Paper.JAMS
