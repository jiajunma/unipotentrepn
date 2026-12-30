import CombUnipotent.LeviExtension.ChartSeriesValue
import CombUnipotent.LeviExtension.TransverseSeriesConstant
import CombUnipotent.LeviExtension.ChartSeriesCharacter

/-! # Complex scalars map to their structural images under the chart-series character -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {A B J : Type} [CommRing A] [CommRing B]
    (v : B →+* (J → MvPowerSeries (Option α) ℂ))
    (I : Ideal B) [Algebra A (B ⧸ I)] (hj : I ≤ RingHom.ker v) (i : J)
    (g : MvPowerSeries (Option α) ℂ →+* B)

/-- Complex scalars map to their structural images under the chart-series character. -/
theorem chart_series_constant (hg : common_section v g) [Algebra ℂ A] (hℂ : ∀ z : ℂ, algebraMap A (B ⧸ I) (algebraMap ℂ A z) = Ideal.Quotient.mk I (g (algebraMap ℂ (MvPowerSeries (Option α) ℂ) z))) : ∀ z : ℂ, chartSeriesCharacter α (A := A) v I hj i (algebraMap ℂ A z) = algebraMap ℂ (FractionRing (MvPowerSeries Unit ℂ)) z := by
  intro z
  calc
    chartSeriesCharacter α (A := A) v I hj i (algebraMap ℂ A z) =
        transverse_series α (algebraMap ℂ (MvPowerSeries (Option α) ℂ) z) :=
      chart_series_value (α := α) (v := v) (I := I) (hj := hj) (i := i) (g := g)
        (hg := hg) (a := algebraMap ℂ A z)
        (r := algebraMap ℂ (MvPowerSeries (Option α) ℂ) z) (ha := hℂ z)
    _ = algebraMap ℂ (FractionRing (MvPowerSeries Unit ℂ)) z :=
      transverse_series_constant α z

end BMSZ.Theory.LeviExtension.Effective
