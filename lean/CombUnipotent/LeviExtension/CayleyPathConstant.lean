import CombUnipotent.Orbit.Eigenflag.Variation
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Constant coefficients turn hD into the origin identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (F : E → V)
    (D : MvPowerSeries σ ℂ ⊗[ℂ] V)

/-- Constant coefficients turn hD into the origin identity. -/
theorem cayley_path_constant
    (hD : ∀ l : Dual ℂ V, rational_value e MvPowerSeries.X (fun y ↦ l (F y)) (read l D)) :
    ∀ l : Dual ℂ V, origin σ ℂ (read l D) = l (F 0) := by
  intro l
  simpa [origin] using (hD l).constantCoeff

end BMSZ.Theory.LeviExtension.Effective
