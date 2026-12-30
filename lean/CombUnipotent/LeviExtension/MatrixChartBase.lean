import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel

/-! # The coordinate polynomial reduces to a Kronecker delta sum -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ))

/-- The coordinate polynomial reduces to a Kronecker delta sum. -/
theorem matrix_chart_base (i : ι) :
    matrixChartPolynomial b ((LinearMap.proj i).comp b.toLinearMap) = MvPolynomial.X i := by
  apply BMSZ.Orbit.Eigenflag.polynomial_ext b
  intro y
  calc
    _ = ((LinearMap.proj i).comp b.toLinearMap) y := matrix_chart_entry_eval b _ _
    _ = MvPolynomial.aeval (b y) (MvPolynomial.X i) := by
      simp [LinearMap.comp_apply]

end BMSZ.Theory.LeviExtension.Effective
