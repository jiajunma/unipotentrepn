import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Opposite centered shifts cancel after composition -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {X ι B : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (u : ↥U)
    [CommRing B] [Algebra ℂ B] (a : MvPolynomial ι ℂ →ₐ[ℂ] B)

/-- Opposite centered shifts cancel after composition. -/
theorem centered_chart_comp : (a.comp (centeredChartShift b (u, (0 : ℂ)))).comp (centeredChartShift b (-(u, (0 : ℂ)))) = a := by
  apply AlgHom.ext
  intro p
  simp only [AlgHom.comp_apply]
  rw [(centered_chart_inverse b (u, (0 : ℂ))).2 p]

end BMSZ.Theory.LeviExtension.Effective
