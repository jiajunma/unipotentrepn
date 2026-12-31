import CombUnipotent.LeviExtension.PencilEntryZero
import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.MatrixChartSurjective
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.GeometricRead
import CombUnipotent.LeviExtension.MatrixChartEntry

/-! # Each matrix-chart entry has the required value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {M Ω ι : Type} [AddCommGroup M] [Module ℂ M] [Field Ω] [Algebra ℂ Ω]
    [Fintype ι] [DecidableEq ι] (U : Submodule ℂ M)
    (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (T : M)

/-- Each matrix-chart entry has the required value. -/
theorem pencil_entry_value (Y : Ω ⊗[ℂ] M) (c : Ω)
    (q : MvPolynomial ι ℂ →ₐ[ℂ] Ω)
    (ht : q (matrixChartPolynomial b (matrixChartEntry U (none : Option (Dual ℂ M)))) = c)
    (hq : ∀ L : Dual ℂ M, q (matrixChartPolynomial b (matrixChartEntry U (some L))) = read L (Y - ((1 : Ω) ⊗ₜ[ℂ] T))) :
    ∀ i : Option (Dual ℂ M), q (matrixChartPresentation U b (MvPolynomial.X i)) = geometricRead Ω (i.getD (0 : Dual ℂ M)) Y + (algebraMap ℂ Ω (-((i.getD (0 : Dual ℂ M)) T)) + c * algebraMap ℂ Ω (matrixChartEntry U i (0, 1))) := by
  intro i
  rw [matrix_chart_parameter_map U b i]
  cases i with
  | none =>
      rw [ht]
      simp [matrixChartEntry, pencil_entry_zero]
  | some L =>
      rw [hq L]
      simp [matrixChartEntry, geometricRead, map_sub, read_pure, Algebra.smul_def,
        sub_eq_add_neg]

end BMSZ.Theory.LeviExtension.CompactBase
