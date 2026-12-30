import CombUnipotent.LeviExtension.CenteredChartEntry
import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Evaluate the shifted entry polynomial and its algebra map image -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {X ι B : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (u : ↥U)
    [CommRing B] [Algebra ℂ B] (a : MvPolynomial ι ℂ →ₐ[ℂ] B)

/-- Evaluate the shifted entry polynomial and its algebra map image. -/
theorem centered_chart_section_entry (l : Dual ℂ X) :
    (a.comp (centeredChartShift b (u, 0)))
        (matrixChartPolynomial b (matrixChartEntry U (some l))) =
      a (matrixChartPolynomial b (matrixChartEntry U (some l))) +
        algebraMap ℂ B (l (u : X)) := by
  change a (centeredChartShift b (u, 0)
      (matrixChartPolynomial b (matrixChartEntry U (some l)))) = _
  rw [centered_chart_entry (U := U) (b := b) (u := u) (l := l), map_add]
  congr 1
  exact a.commutes (l (u : X))

end BMSZ.Theory.LeviExtension.Effective
