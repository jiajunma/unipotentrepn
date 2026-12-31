import CombUnipotent.Orbit.Eigenflag.Variation
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Map the standard local-point series along u -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (F : E → V)
    (D : MvPowerSeries σ ℂ ⊗[ℂ] V)

/-- Map the standard local-point series along u. -/
theorem cayley_path_point (u : MvPowerSeries σ ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ) : local_point (fun j : σ ↦ u (MvPowerSeries.X j)) := by
  exact (local_point.series σ).map u

end BMSZ.Theory.LeviExtension.Effective
