import CombUnipotent.LeviExtension.OrbitChartOrbit
import CombUnipotent.Orbit.Eigenflag.ParameterCoordinates
import CombUnipotent.Orbit.Eigenflag.AffineDirection

/-! # The affine chart coordinate is linear in v with the asserted coefficient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {U α : Type} [AddCommGroup U] [Module ℂ U]
    (w : U ≃ₗ[ℂ] (α → ℂ)) (e : (U × ℂ) ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ)

/-- The affine chart coordinate is linear in v with the asserted coefficient. -/
theorem orbit_chart_add
    (he : ∀ y : U × ℂ, ∀ i : Option α, e y i = i.elim y.2 (w y.1))
    (v : U) :
    ∀ i, w ((affine_direction e a).1 + (a none).snd • v) i =
      (a (some i)).snd + w v i * (a none).snd := by
  intro i
  have hcoord : w (affine_direction e a).1 i = (a (some i)).snd :=
    orbit_chart_orbit (w := w) (e := e) (a := a) he i
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcoord]
  ring

end BMSZ.Theory.LeviExtension.Effective
