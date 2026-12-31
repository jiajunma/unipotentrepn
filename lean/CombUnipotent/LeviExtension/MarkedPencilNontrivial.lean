import CombUnipotent.LeviExtension.MarkedPencilTime
import CombUnipotent.LeviExtension.SignedPencilPoint
import CombUnipotent.LeviExtension.TransverseSeriesConstant

/-! # The marked pencil has nonzero time -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {α Ω : Type} [Finite α] [Field Ω] [Algebra ℂ Ω]
    [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    [IsScalarTower ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    (q : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- The marked pencil has nonzero time. -/
theorem marked_pencil_nontrivial (hq : q (MvPowerSeries.X none) = MvPowerSeries.X ()) :
    ((IsScalarTower.toAlgHom ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω).comp (IsScalarTower.toAlgHom ℂ (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ)))) (q (MvPowerSeries.X none)) ≠ 0 := by
  rw [marked_pencil_time q hq]
  intro hc
  have ht : transverse_series α (MvPowerSeries.X none) ≠ 0 :=
    (transverse_series_values α).1
  apply ht
  apply (algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω).injective
  simpa using hc

end BMSZ.Theory.LeviExtension.CompactBase
