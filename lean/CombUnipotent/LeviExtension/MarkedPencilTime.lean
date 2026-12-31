import CombUnipotent.LeviExtension.TransverseSeriesConstant
import CombUnipotent.LeviExtension.SignedPencilPoint

/-! # The marked pencil time agrees with the transverse series time -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {α Ω : Type} [Finite α] [Field Ω] [Algebra ℂ Ω]
    [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    [IsScalarTower ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    (q : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- The marked pencil time agrees with the transverse series time. -/
theorem marked_pencil_time (hq : q (MvPowerSeries.X none) = MvPowerSeries.X ()) :
    ((IsScalarTower.toAlgHom ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω).comp (IsScalarTower.toAlgHom ℂ (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ)))) (q (MvPowerSeries.X none)) = algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω (transverse_series α (MvPowerSeries.X none)) := by
  rw [hq]
  simp only [transverse_series, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, centered_subst_X, Option.elim_none]
  rfl

end BMSZ.Theory.LeviExtension.CompactBase
