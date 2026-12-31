import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.Orbit.Eigenflag.SeriesTangent
import CombUnipotent.Orbit.Eigenflag.SeriesCoordinates
import CombUnipotent.Orbit.Eigenflag.OrbitAxes

/-! # Cancel the equivalence and apply the vanishing hypothesis -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {α : Type} [Finite α]
    (W : α → MvPowerSeries (Option α) ℂ)
    (f : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries (Option α) ℂ)
variable (e : MvPowerSeries (Option α) ℂ ≃ₐ[ℂ] MvPowerSeries (Option α) ℂ)
    (r : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- Cancel the equivalence and apply the vanishing hypothesis. -/
theorem series_path_orbit
    (hwe : ∀ i, e (X (some i)) = W i)
    (hwr : ∀ i, r (X (some i)) = 0) :
    ∀ i, (r.comp e.symm.toAlgHom) (W i) = 0 := by
  intro i
  rw [← hwe i]
  simpa using hwr i

end BMSZ.Theory.LeviExtension.Effective
