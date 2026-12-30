import CombUnipotent.LeviExtension.MatrixChartEntries
import CombUnipotent.LeviExtension.MatrixChartValue
import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Factor the presentation through evaluation at a constructed functional -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {D : Type} [CommRing D] [Algebra ℂ D]

/-- Factor the presentation through evaluation at a constructed functional. -/
theorem matrix_chart_factor
    (w : Dual ℂ X →ₗ[ℂ] D)
    (hw : ∀ l : Dual ℂ X, (∀ y : ↥U, l (y : X) = 0) → w l = 0)
    (z : D) (f : Option (Dual ℂ X) → D) (hz : f none = z)
    (hf : ∀ l : Dual ℂ X, f (some l) = w l) :
    ∃ γ : MvPolynomial ι ℂ →ₐ[ℂ] D,
      ∀ p : MvPolynomial (Option (Dual ℂ X)) ℂ,
        γ (matrixChartPresentation U b p) = MvPolynomial.aeval f p := by
  classical
  obtain ⟨d, hd⟩ := matrix_chart_entries (U := U) w hw z f hz hf
  refine ⟨matrixChartEvaluation b d, fun p ↦ ?_⟩
  have h : (matrixChartEvaluation b d).comp (matrixChartPresentation U b) =
      (MvPolynomial.aeval f : MvPolynomial (Option (Dual ℂ X)) ℂ →ₐ[ℂ] D) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply]
    rw [matrix_chart_parameter_map U b j,
      matrix_chart_value b d (matrixChartEntry U j), hd j, MvPolynomial.aeval_X]
  exact congrArg (fun g ↦ g p) h

end BMSZ.Theory.LeviExtension.Effective
