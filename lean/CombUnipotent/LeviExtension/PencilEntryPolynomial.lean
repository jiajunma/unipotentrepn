import CombUnipotent.LeviExtension.PencilEntryVariable
import CombUnipotent.LeviExtension.MatrixChartSurjective
import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.GeometricRead
import CombUnipotent.LeviExtension.MatrixChartEntry

/-! # The presentation is determined by its matrix-chart generators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {M Ω ι : Type} [AddCommGroup M] [Module ℂ M] [Field Ω] [Algebra ℂ Ω]
    [Fintype ι] [DecidableEq ι] (U : Submodule ℂ M)
    (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (T : M)

/-- The presentation is determined by its matrix-chart generators. -/
theorem pencil_entry_polynomial (y : ↥U × ℂ) (f : MvPolynomial (Option (Dual ℂ M)) ℂ) :
    MvPolynomial.aeval (b y) ((matrixChartPresentation U b) f) =
      MvPolynomial.aeval (fun i : Option (Dual ℂ M) ↦ (i.getD (0 : Dual ℂ M)) (T + (y.1 : M)) + (-((i.getD (0 : Dual ℂ M)) T) + y.2 * matrixChartEntry U i (0, 1))) f := by
  classical
  have h :
      (MvPolynomial.aeval (b y)).comp (matrixChartPresentation U b) =
        MvPolynomial.aeval (fun i : Option (Dual ℂ M) ↦
          (i.getD (0 : Dual ℂ M)) (T + (y.1 : M)) +
            (-((i.getD (0 : Dual ℂ M)) T) +
              y.2 * matrixChartEntry U i (0, 1))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact pencil_entry_variable (U := U) (b := b) (T := T) y i
  simpa only [AlgHom.comp_apply] using congrArg (fun g => g f) h

end BMSZ.Theory.LeviExtension.CompactBase
