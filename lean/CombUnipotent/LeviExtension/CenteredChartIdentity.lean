import CombUnipotent.LeviExtension.CenteredChartLinear
import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # The centered shift fixes the polynomial when l u vanishes -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ)) (u : E)

/-- The centered shift fixes the polynomial when l u vanishes. -/
theorem centered_chart_identity (l : Dual ℂ E) (h : l u = 0) :
    centeredChartShift b u (matrixChartPolynomial b l) = matrixChartPolynomial b l := by
  rw [centered_chart_linear b u l, h, map_zero, add_zero]

end BMSZ.Theory.LeviExtension.Effective
