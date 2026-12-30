import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.CenteredChartShift

/-! # The centered shift adds l u to the chart polynomial -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ)) (u : E)

/-- The centered shift adds l u to the chart polynomial. -/
theorem centered_chart_linear (l : Dual ℂ E) : centeredChartShift b u (matrixChartPolynomial b l) = matrixChartPolynomial b l + MvPolynomial.C (l u) := by
  apply MvPolynomial.funext
  intro x
  obtain ⟨y, rfl⟩ := b.surjective x
  have h := DFunLike.congr_fun (centered_chart_eval b u y) (matrixChartPolynomial b l)
  rw [AlgHom.comp_apply] at h
  have hleft :
      MvPolynomial.aeval (b y) (centeredChartShift b u (matrixChartPolynomial b l)) =
        l (y + u) := by
    rw [h, matrix_chart_entry_eval]
  change MvPolynomial.aeval (b y) (centeredChartShift b u (matrixChartPolynomial b l)) =
    MvPolynomial.aeval (b y) (matrixChartPolynomial b l + MvPolynomial.C (l u))
  rw [hleft]
  simp [map_add, matrix_chart_entry_eval]

end BMSZ.Theory.LeviExtension.Effective
