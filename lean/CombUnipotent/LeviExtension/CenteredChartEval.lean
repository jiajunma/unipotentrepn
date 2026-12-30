import CombUnipotent.LeviExtension.CenteredChartVariable
import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # It suffices to compare the two algebra maps on each variable -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ)) (u : E)

/-- It suffices to compare the two algebra maps on each variable. -/
theorem centered_chart_eval (y : E) :
    (MvPolynomial.aeval (b y)).comp (centeredChartShift b u) =
      MvPolynomial.aeval (b (y + u)) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, centered_chart_variable]
  simp [map_add]

end BMSZ.Theory.LeviExtension.Effective
