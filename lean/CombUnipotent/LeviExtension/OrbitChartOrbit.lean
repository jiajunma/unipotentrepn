import CombUnipotent.LeviExtension.OrbitChartVariables
import CombUnipotent.Orbit.Eigenflag.ParameterCoordinates
import CombUnipotent.Orbit.Eigenflag.AffineDirection

/-! # Evaluate the coordinate identity at each some-index -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {U α : Type} [AddCommGroup U] [Module ℂ U]
    (w : U ≃ₗ[ℂ] (α → ℂ)) (e : (U × ℂ) ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ)

/-- Evaluate the coordinate identity at each some-index. -/
theorem orbit_chart_orbit (he : ∀ y : U × ℂ, ∀ i : Option α, e y i = i.elim y.2 (w y.1)) :
    ∀ i, w (affine_direction e a).1 i = (a (some i)).snd := by
  intro i
  have h := he (affine_direction e a) (some i)
  rw [orbit_chart_variables (e := e) (a := a) (some i)] at h
  simpa using h.symm

end BMSZ.Theory.LeviExtension.Effective
