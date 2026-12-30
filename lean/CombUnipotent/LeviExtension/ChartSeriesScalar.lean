import CombUnipotent.LeviExtension.ChartSeriesConstant
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.LeviExtension.TransverseSeriesConstant

/-! # Complex scalars pass through the transverse series constantly -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {A B J : Type} [CommRing A] [CommRing B]
    (v : B →+* (J → MvPowerSeries (Option α) ℂ))
    (I : Ideal B) [Algebra A (B ⧸ I)] (hj : I ≤ RingHom.ker v) (i : J)
    (g : MvPowerSeries (Option α) ℂ →+* B)
    {Ω : Type} [Field Ω] [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]

/-- Complex scalars pass through the transverse series constantly. -/
theorem chart_series_scalar (hg : common_section v g) [Algebra ℂ A] [Algebra ℂ Ω]
    [IsScalarTower ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    (hℂ : ∀ z : ℂ, algebraMap A (B ⧸ I) (algebraMap ℂ A z) =
      Ideal.Quotient.mk I (g (algebraMap ℂ (MvPowerSeries (Option α) ℂ) z))) :
    ∀ z : ℂ, algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
      (chartSeriesCharacter α (A := A) v I hj i (algebraMap ℂ A z)) =
      algebraMap ℂ Ω z := by
  intro z
  rw [chart_series_constant α v I hj i g hg hℂ z]
  exact (IsScalarTower.algebraMap_apply ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω z).symm

end BMSZ.Theory.LeviExtension.Effective
