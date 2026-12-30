import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.Orbit.Eigenflag.CartanGraphLength

/-! # The transverse series preserves scalar constants -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module MvPowerSeries
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {A B C ι Ω : Type}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A C]
    [Field Ω] [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]

/-- The transverse series preserves scalar constants. -/
theorem transverse_series_constant (z : ℂ) :
    transverse_series α (algebraMap ℂ (MvPowerSeries (Option α) ℂ) z) =
      algebraMap ℂ (FractionRing (MvPowerSeries Unit ℂ)) z := by
  unfold transverse_series
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AlgHom.commutes]
  exact (IsScalarTower.algebraMap_apply ℂ (MvPowerSeries Unit ℂ)
    (FractionRing (MvPowerSeries Unit ℂ)) z).symm

end BMSZ.Theory.LeviExtension.Effective
