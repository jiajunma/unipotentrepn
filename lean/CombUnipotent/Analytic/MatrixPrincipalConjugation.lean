import CombUnipotent.Analytic.MatrixReference
import CombUnipotent.Analytic.MatrixGradingChain
import CombUnipotent.Analytic.MatrixPrincipalSign
import CombUnipotent.Analytic.MatrixShiftedCoordinates
import CombUnipotent.Analytic.UnitEquations
import CombUnipotent.Analytic.UnitGeneration
import CombUnipotent.Analytic.Orbit
import CombUnipotent.Analytic.MatrixDiagonalCriterion

/-! # Independence of the basis for the reference sign -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_principal_conjugate {n : ℕ} (u : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ)) (unitAdj (Matrix (Fin n) (Fin n) ℂ) u (matrixPrincipal n)) = neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) := by
  have hP : neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) ∈
      Subgroup.center ((Matrix (Fin n) (Fin n) ℂ)ˣ) := by
    rw [matrix_principal_unit]
    exact (Subgroup.center _).pow_mem matrix_central_negative _
  change neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ))
    ((unitData (Matrix (Fin n) (Fin n) ℂ)).adj u (matrixPrincipal n)) = _
  rw [neutral_conjugate, Subgroup.mem_center_iff.mp hP u, mul_assoc,
    mul_inv_cancel, mul_one]

end BMSZ.Counting.Analytic
