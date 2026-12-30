import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # The centered chart shift fixes constant polynomials -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ)) (u : E)

/-- The centered chart shift fixes constant polynomials. -/
theorem centered_chart_constant (c : ℂ) :
    (centeredChartShift b u) (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [centeredChartShift]

end BMSZ.Theory.LeviExtension.Effective
