import CombUnipotent.LeviExtension.CayleyPathPoint
import CombUnipotent.LeviExtension.CayleyPathZero

/-! # Substituting hq reduces the goal exactly to h1 -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {α : Type} [Finite α]
    (u : MvPowerSeries Unit ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ)
    (q : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- Substituting hq reduces the goal exactly to h1. -/
theorem pencil_tangent_value (h1 : (u (MvPowerSeries.X ())).snd = 1) (hq : q (MvPowerSeries.X none) = MvPowerSeries.X ()) : (u (q (MvPowerSeries.X none))).snd = 1 := by
  rw [hq]
  exact h1

end BMSZ.Theory.LeviExtension.Effective
