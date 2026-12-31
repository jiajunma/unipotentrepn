import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.Orbit.Eigenflag.SeriesTangent
import CombUnipotent.Orbit.Eigenflag.SeriesCoordinates
import CombUnipotent.Orbit.Eigenflag.OrbitAxes

/-! # The composite is the origin point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {α : Type} [Finite α]
    (W : α → MvPowerSeries (Option α) ℂ)
    (f : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries (Option α) ℂ)
variable (e : MvPowerSeries (Option α) ℂ ≃ₐ[ℂ] MvPowerSeries (Option α) ℂ)
    (r : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- The composite is the origin point. -/
theorem series_path_origin {α : Type} [Finite α] (r : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ) : (origin Unit ℂ).comp r = origin (Option α) ℂ := by
  exact series_point ((origin Unit ℂ).comp r)

end BMSZ.Theory.LeviExtension.Effective
