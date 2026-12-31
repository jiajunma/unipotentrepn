import CombUnipotent.LeviExtension.SignedPencilPoint
import CombUnipotent.LeviExtension.TransverseSeriesConstant

/-! # The marked pencil point follows from signed_pencil_point without a condition on X none -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {α Ω : Type} [Finite α] [Field Ω] [Algebra ℂ Ω]
    [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    [IsScalarTower ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    (q : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- The marked pencil point follows from signed_pencil_point without a condition on X none. -/
theorem marked_pencil_point : local_point (fun i : Option α ↦ ((IsScalarTower.toAlgHom ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω).comp (IsScalarTower.toAlgHom ℂ (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ)))) (q (MvPowerSeries.X i))) := by
  exact signed_pencil_point
    (((IsScalarTower.toAlgHom ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω).comp
      (IsScalarTower.toAlgHom ℂ (MvPowerSeries Unit ℂ)
        (FractionRing (MvPowerSeries Unit ℂ)))).comp q)

end BMSZ.Theory.LeviExtension.CompactBase
