import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # The centered shift fixes each chart variable up to its prescribed translation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ)) (u : E)

/-- The centered shift fixes each chart variable up to its prescribed translation. -/
theorem centered_chart_variable (i : ι) :
    centeredChartShift b u (MvPolynomial.X i) =
      MvPolynomial.X i + MvPolynomial.C (b u i) := by
  simp [centeredChartShift]

end BMSZ.Theory.LeviExtension.Effective
