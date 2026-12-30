import CombUnipotent.LeviExtension.CenteredChartVariable
import CombUnipotent.LeviExtension.CenteredChartConstant
import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Composition of centered shifts adds their translations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ)) (u : E)

/-- Composition of centered shifts adds their translations. -/
theorem centered_chart_compose (w : E) :
    (centeredChartShift b u).comp (centeredChartShift b w) =
      centeredChartShift b (u + w) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, centered_chart_variable, map_add,
    centered_chart_constant, Pi.add_apply]
  exact add_assoc _ _ _

end BMSZ.Theory.LeviExtension.Effective
