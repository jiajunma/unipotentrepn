import CombUnipotent.LeviExtension.CenteredChartLinear
import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # The centered shift translates the linear-entry polynomial by its value at (u, 0) -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {X ι B : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (u : ↥U)
    [CommRing B] [Algebra ℂ B] (a : MvPolynomial ι ℂ →ₐ[ℂ] B)

/-- The centered shift translates the linear-entry polynomial by its value at (u, 0). -/
theorem centered_chart_entry (l : Dual ℂ X) :
    centeredChartShift b (u, 0) (matrixChartPolynomial b (matrixChartEntry U (some l))) =
      matrixChartPolynomial b (matrixChartEntry U (some l)) + MvPolynomial.C (l (u : X)) := by
  exact centered_chart_linear b (u, 0) (matrixChartEntry U (some l))

end BMSZ.Theory.LeviExtension.Effective
