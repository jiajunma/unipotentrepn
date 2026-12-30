import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel

/-! # Every linear form is the sum of its coordinate coefficients times the coordinate functionals -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ))

/-- Every linear form is the sum of its coordinate coefficients times the coordinate functionals. -/
theorem matrix_chart_dual_sum (l : Dual ℂ E) :
    ∑ i : ι, l (b.symm (Pi.basisFun ℂ ι i)) • ((LinearMap.proj i).comp b.toLinearMap) = l := by
  apply LinearMap.ext
  intro y
  first
  | simpa [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      LinearMap.comp_apply, smul_eq_mul, mul_comm] using
      (BMSZ.Orbit.Eigenflag.linear_coordinate_sum (l.comp b.symm.toLinearMap) (b y))
  | simpa [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      LinearMap.comp_apply, smul_eq_mul, mul_comm] using
      (BMSZ.Orbit.Eigenflag.linear_coordinate_sum (l.comp b.symm.toLinearMap) (b y)).symm

end BMSZ.Theory.LeviExtension.Effective
