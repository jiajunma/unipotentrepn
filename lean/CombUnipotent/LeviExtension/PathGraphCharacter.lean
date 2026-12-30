import CombUnipotent.LeviExtension.TransverseSeriesConstant
import CombUnipotent.Orbit.Eigenflag.OrbitSeriesSection

/-! # Postcomposition with the fraction-field inclusion is injective -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open MvPowerSeries

variable (α : Type) [Finite α] {B : Type} [CommRing B] [Algebra ℂ B]
    (g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] B)
    (p : B →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- Postcomposition with the fraction-field inclusion is injective. -/
theorem path_graph_character :
    Function.Injective (fun f : B →ₐ[ℂ] MvPowerSeries Unit ℂ ↦
      (algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))).comp f.toRingHom) := by
  intro f₁ f₂ h
  apply AlgHom.ext
  intro b
  apply IsFractionRing.injective (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))
  simpa using congrArg (fun k => k b) h

end BMSZ.Theory.LeviExtension.Effective
