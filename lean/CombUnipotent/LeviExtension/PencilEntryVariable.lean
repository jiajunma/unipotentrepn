import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.MatrixChartSurjective
import CombUnipotent.LeviExtension.GeometricRead
import CombUnipotent.LeviExtension.MatrixChartEntry

/-! # Entry evaluation reduces the goal to two label cases -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {M Ω ι : Type} [AddCommGroup M] [Module ℂ M] [Field Ω] [Algebra ℂ Ω]
    [Fintype ι] [DecidableEq ι] (U : Submodule ℂ M)
    (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (T : M)

/-- Entry evaluation reduces the goal to two label cases. -/
theorem pencil_entry_variable (y : ↥U × ℂ) (i : Option (Dual ℂ M)) : MvPolynomial.aeval (b y) (matrixChartPresentation U b (MvPolynomial.X i)) = (i.getD (0 : Dual ℂ M)) (T + (y.1 : M)) + (-((i.getD (0 : Dual ℂ M)) T) + y.2 * matrixChartEntry U i (0, 1)) := by
  rw [matrix_chart_parameter_map U b i, matrix_chart_entry_eval b _ y]
  cases i with
  | none =>
      simp [matrixChartEntry] <;> ring
  | some L =>
      simp [matrixChartEntry, map_add] <;> ring

end BMSZ.Theory.LeviExtension.CompactBase
