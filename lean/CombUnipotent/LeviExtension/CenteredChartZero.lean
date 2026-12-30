import CombUnipotent.LeviExtension.CenteredChartVariable
import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # The zero shift fixes every polynomial variable -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ)) (u : E)

/-- The zero shift fixes every polynomial variable. -/
theorem centered_chart_zero : centeredChartShift b 0 = AlgHom.id ℂ (MvPolynomial ι ℂ) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [centered_chart_variable (b := b) (u := (0 : E)) i]
  have hb : b (0 : E) = (0 : ι → ℂ) := map_zero b
  have hbi : b (0 : E) i = 0 := by
    simpa using congrFun hb i
  simp [hbi]

end BMSZ.Theory.LeviExtension.Effective
