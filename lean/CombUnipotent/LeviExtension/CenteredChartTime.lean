import CombUnipotent.LeviExtension.CenteredChartIdentity
import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # The time polynomial vanishes at the shift center -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {X ι B : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (u : ↥U)
    [CommRing B] [Algebra ℂ B] (a : MvPolynomial ι ℂ →ₐ[ℂ] B)

/-- The time polynomial vanishes at the shift center. -/
theorem centered_chart_time :
    centeredChartShift b (u, 0) (matrixChartPolynomial b (matrixChartEntry U none)) =
      matrixChartPolynomial b (matrixChartEntry U none) := by
  apply centered_chart_identity b (u, 0) (matrixChartEntry U none)
  simp [matrixChartEntry]

end BMSZ.Theory.LeviExtension.Effective
