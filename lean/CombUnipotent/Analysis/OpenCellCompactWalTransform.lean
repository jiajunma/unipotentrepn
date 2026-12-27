import CombUnipotent.Analysis.OpenCellCompactWalTrace

/-! # Conjugation and transposed conjugation in orthonormal coordinates -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory Filter Topology
open scoped Classical InnerProductSpace Matrix

namespace Compact.Siegel
namespace Radical
open ContinuousLinearMap
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
local notation "Mat" => (D →L[ℝ] D)

abbrev Index (D : Type*) [NormedAddCommGroup D] [InnerProductSpace ℝ D] :=
  Fin (Module.finrank ℝ D)

def coord : Mat ≃ₗ[ℝ] Matrix (Index D) (Index D) ℝ :=
  LinearMap.toContinuousLinearMap.symm.trans
    (LinearMap.toMatrix (stdOrthonormalBasis ℝ D).toBasis (stdOrthonormalBasis ℝ D).toBasis)

theorem coord_mul (A B : Mat) : coord (A*B) = coord A * coord B :=
  LinearMap.toMatrix_mul _ _ _

theorem coord_adj (A : Mat) : coord (adjoint A) = (coord A)ᵀ := by
  let b := stdOrthonormalBasis ℝ D
  change LinearMap.toMatrix b.toBasis b.toBasis (adjoint A).toLinearMap = _
  rw [← adjoint_toLinearMap,LinearMap.toMatrix_adjoint,Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

def tr (A : Mat) := LinearMap.trace ℝ _ A.toLinearMap

theorem coord_tr (A : Mat) : (coord A).trace = tr A :=
  (LinearMap.trace_eq_matrix_trace ℝ (stdOrthonormalBasis ℝ D).toBasis A.toLinearMap).symm

def twist (A : Mat) : Module.End ℝ Mat where
  toFun X := A*X*adjoint A
  map_add' X Y := by rw [mul_add,add_mul]
  map_smul' r X := by rw [RingHom.id_apply,mul_smul_comm,smul_mul_assoc]

def flip (D : Type*) [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] : Module.End ℝ (D →L[ℝ] D) where
  toFun := adjoint
  map_add' := map_add _
  map_smul' r X := by rw [map_smulₛₗ,starRingEnd_apply,star_trivial,RingHom.id_apply]

theorem coord_twist (A : Mat) (X : Matrix (Index D) (Index D) ℝ) :
    coord.conj (twist A) X = coord A*X*(coord A)ᵀ := by
  change coord (A*(coord.symm X)*adjoint A) = _
  rw [coord_mul,coord_mul,coord_adj,LinearEquiv.apply_symm_apply]

theorem coord_twist_flip (A : Mat) (X : Matrix (Index D) (Index D) ℝ) :
    coord.conj (twist A * flip D) X = coord A*Xᵀ*(coord A)ᵀ := by
  change coord (A*adjoint (coord.symm X)*adjoint A) = _
  rw [coord_mul,coord_mul,coord_adj,coord_adj,LinearEquiv.apply_symm_apply]

end Radical
end Compact.Siegel
end BMSZ.Analysis.OpenCell
