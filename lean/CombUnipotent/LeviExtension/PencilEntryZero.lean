import CombUnipotent.LeviExtension.GeometricRead
import CombUnipotent.LeviExtension.MatrixChartSurjective
import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.MatrixChartEntry

/-! # The geometric read of the zero functional vanishes -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {M Ω ι : Type} [AddCommGroup M] [Module ℂ M] [Field Ω] [Algebra ℂ Ω]
    [Fintype ι] [DecidableEq ι] (U : Submodule ℂ M)
    (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (T : M)

/-- The geometric read of the zero functional vanishes. -/
theorem pencil_entry_zero (Y : Ω ⊗[ℂ] M) : geometricRead Ω (0 : Dual ℂ M) Y = 0 := by
  induction Y using TensorProduct.induction_on with
  | zero =>
      change read (0 : Dual ℂ M) 0 = 0
      exact map_zero _
  | tmul a x =>
      change read (0 : Dual ℂ M) (a ⊗ₜ[ℂ] x) = 0
      rw [read_pure]
      simp
  | add Y₁ Y₂ ih₁ ih₂ =>
      change read (0 : Dual ℂ M) (Y₁ + Y₂) = 0
      rw [map_add]
      change read (0 : Dual ℂ M) Y₁ = 0 at ih₁
      change read (0 : Dual ℂ M) Y₂ = 0 at ih₂
      rw [ih₁, ih₂, add_zero]

end BMSZ.Theory.LeviExtension.CompactBase
