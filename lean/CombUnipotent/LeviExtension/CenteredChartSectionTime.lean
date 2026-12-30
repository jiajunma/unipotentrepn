import CombUnipotent.LeviExtension.CenteredChartTime
import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Composing with the centered shift fixes the time polynomial -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {X ι B : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (u : ↥U)
    [CommRing B] [Algebra ℂ B] (a : MvPolynomial ι ℂ →ₐ[ℂ] B)

/-- Composing with the centered shift fixes the time polynomial. -/
theorem centered_chart_section_time :
    (a.comp (centeredChartShift b (u, 0))) (matrixChartPolynomial b (matrixChartEntry U none)) =
      a (matrixChartPolynomial b (matrixChartEntry U none)) := by
  rw [AlgHom.comp_apply, centered_chart_time (U := U) (b := b) (u := u)]

end BMSZ.Theory.LeviExtension.Effective
