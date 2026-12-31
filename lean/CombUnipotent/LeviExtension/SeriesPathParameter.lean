import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.Orbit.Eigenflag.SeriesTangent
import CombUnipotent.Orbit.Eigenflag.SeriesCoordinates
import CombUnipotent.Orbit.Eigenflag.OrbitAxes

/-! # The inverse equivalence fixes the none coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {α : Type} [Finite α]
    (W : α → MvPowerSeries (Option α) ℂ)
    (f : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries (Option α) ℂ)
variable (e : MvPowerSeries (Option α) ℂ ≃ₐ[ℂ] MvPowerSeries (Option α) ℂ)
    (r : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- The inverse equivalence fixes the none coordinate. -/
theorem series_path_parameter {α : Type} [Finite α] (e : MvPowerSeries (Option α) ℂ ≃ₐ[ℂ] MvPowerSeries (Option α) ℂ) (r : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ) (he : e (X none) = X none) (hr : r (X none) = X ()) : (r.comp e.symm.toAlgHom) (X none) = X () := by
  have h_inv : e.symm (X none) = X none := by
    have h := congrArg (fun y => e.symm y) he
    rw [e.symm_apply_apply] at h
    exact h.symm
  change r (e.symm (X none)) = X ()
  rw [h_inv, hr]

end BMSZ.Theory.LeviExtension.Effective
