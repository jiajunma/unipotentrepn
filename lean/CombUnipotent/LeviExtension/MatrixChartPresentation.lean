import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry

/-! # The presentation of the ambient chart by all entries and the parameter -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))

/-- The presentation of the ambient chart by all entries and the parameter. -/
def matrixChartPresentation :
    MvPolynomial (Option (Dual ℂ X)) ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  MvPolynomial.aeval (fun j ↦ matrixChartPolynomial b (matrixChartEntry U j))

end BMSZ.Theory.LeviExtension.Effective
