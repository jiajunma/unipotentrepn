import CombUnipotent.Orbit.Eigenflag.ParameterCoordinates
import CombUnipotent.Orbit.Eigenflag.AffineDirection

/-! # Evaluate the inverse image of the coordinate function -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {U α : Type} [AddCommGroup U] [Module ℂ U]
    (w : U ≃ₗ[ℂ] (α → ℂ)) (e : (U × ℂ) ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ)

/-- Evaluate the inverse image of the coordinate function. -/
theorem orbit_chart_variables :
    ∀ i : Option α, e (affine_direction e a) i = (a i).snd := by
  intro i
  change e (e.symm (fun j ↦ (a j).snd)) i = (a i).snd
  rw [e.apply_symm_apply]

end BMSZ.Theory.LeviExtension.Effective
