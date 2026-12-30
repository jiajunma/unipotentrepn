import CombUnipotent.LeviExtension.MatrixChartPolynomial

/-! # Evaluation in a chart from a linear map on the dual -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ))
    {D : Type} [CommRing D] [Algebra ℂ D]

/-- Evaluation in a chart from a linear map on the dual. -/
def matrixChartEvaluation (d : Dual ℂ E →ₗ[ℂ] D) :
    MvPolynomial ι ℂ →ₐ[ℂ] D :=
  MvPolynomial.aeval (fun i ↦ d ((LinearMap.proj i).comp b.toLinearMap))

end BMSZ.Theory.LeviExtension.Effective
