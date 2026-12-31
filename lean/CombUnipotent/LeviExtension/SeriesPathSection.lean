import CombUnipotent.LeviExtension.SeriesPathParameter
import CombUnipotent.LeviExtension.SeriesPathOrbit
import CombUnipotent.LeviExtension.SeriesPathOrigin
import CombUnipotent.LeviExtension.SeriesPathBase
import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.Orbit.Eigenflag.SeriesTangent
import CombUnipotent.Orbit.Eigenflag.SeriesCoordinates
import CombUnipotent.Orbit.Eigenflag.OrbitAxes

/-! # Compose r with the inverse of e and compute its three defining properties -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {α : Type} [Finite α]
    (W : α → MvPowerSeries (Option α) ℂ)
    (f : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries (Option α) ℂ)
variable (e : MvPowerSeries (Option α) ℂ ≃ₐ[ℂ] MvPowerSeries (Option α) ℂ)
    (r : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- Compose r with the inverse of e and compute its three defining properties. -/
theorem series_path_section
    {α : Type} [Finite α]
    (W : α → MvPowerSeries (Option α) ℂ)
    (e : MvPowerSeries (Option α) ℂ ≃ₐ[ℂ] MvPowerSeries (Option α) ℂ)
    (he : e (X none) = X none)
    (hwe : ∀ i, e (X (some i)) = W i) :
    ∃ q : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ,
      q (X none) = X () ∧ (∀ i, q (W i) = 0) ∧
        (origin Unit ℂ).comp q = origin (Option α) ℂ := by
  obtain ⟨r, hr, hwr⟩ := series_path_base (α := α)
  have hs0 : e.symm (X none) = X none := by
    calc
      e.symm (X none) = e.symm (e (X none)) := by rw [he]
      _ = X none := e.symm_apply_apply (X none)
  have hsW : ∀ i, e.symm (W i) = X (some i) := by
    intro i
    calc
      e.symm (W i) = e.symm (e (X (some i))) := by rw [hwe i]
      _ = X (some i) := e.symm_apply_apply (X (some i))
  refine ⟨r.comp e.symm.toAlgHom, ?_, ?_, ?_⟩
  · change r (e.symm (X none)) = X ()
    rw [hs0, hr]
  · intro i
    change r (e.symm (W i)) = 0
    rw [hsW i, hwr i]
  · exact series_path_origin (r.comp e.symm.toAlgHom)

end BMSZ.Theory.LeviExtension.Effective
