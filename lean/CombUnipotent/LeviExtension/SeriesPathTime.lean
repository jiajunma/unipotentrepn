import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.Orbit.Eigenflag.SeriesTangent
import CombUnipotent.Orbit.Eigenflag.SeriesCoordinates
import CombUnipotent.Orbit.Eigenflag.OrbitAxes

/-! # Evaluation at the tangent variable and substitution give the desired equality -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {α : Type} [Finite α]
    (W : α → MvPowerSeries (Option α) ℂ)
    (f : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries (Option α) ℂ)

/-- Evaluation at the tangent variable and substitution give the desired equality. -/
theorem series_path_time (ht : f (X none) = X none)
    (u : MvPowerSeries (Option α) ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ)
    (v : MvPowerSeries (Option α) ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ)
    (he : u.comp f = v.comp f) :
    u (X none) = v (X none) := by
  have h := congrArg (fun g => g (X none)) he
  change u (f (X none)) = v (f (X none)) at h
  rw [ht] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective
