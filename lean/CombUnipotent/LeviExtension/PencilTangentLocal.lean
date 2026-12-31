import CombUnipotent.LeviExtension.CayleyPathPoint
import CombUnipotent.LeviExtension.CayleyPathZero

/-! # The composite satisfies local_point unconditionally -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {α : Type} [Finite α]
    (u : MvPowerSeries Unit ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ)
    (q : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- The composite satisfies local_point unconditionally. -/
theorem pencil_tangent_local {α : Type} [Finite α] (u : MvPowerSeries Unit ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ) (q : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ) : local_point (fun i : Option α ↦ u (q (MvPowerSeries.X i))) := by
  simpa only [AlgHom.comp_apply] using (cayley_path_point (u.comp q))

end BMSZ.Theory.LeviExtension.Effective
