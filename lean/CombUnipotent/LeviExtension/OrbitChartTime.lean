import CombUnipotent.LeviExtension.OrbitChartVariables
import CombUnipotent.Orbit.Eigenflag.ParameterCoordinates
import CombUnipotent.Orbit.Eigenflag.AffineDirection

/-! # Evaluate the defining coordinate identity at none -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {U α : Type} [AddCommGroup U] [Module ℂ U]
    (w : U ≃ₗ[ℂ] (α → ℂ)) (e : (U × ℂ) ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ)

/-- Evaluate the defining coordinate identity at none. -/
theorem orbit_chart_time (he : ∀ y : U × ℂ, ∀ i : Option α, e y i = i.elim y.2 (w y.1)) : (affine_direction e a).2 = (a none).snd := by
  have hcoord : e (affine_direction e a) = fun j => (a j).snd := by
    change e (e.symm (fun j => (a j).snd)) = (fun j => (a j).snd)
    exact e.apply_symm_apply _
  have hnone : e (affine_direction e a) none = (a none).snd := by
    rw [hcoord]
  have hhe := he (affine_direction e a) none
  exact hhe.symm.trans hnone

end BMSZ.Theory.LeviExtension.Effective
