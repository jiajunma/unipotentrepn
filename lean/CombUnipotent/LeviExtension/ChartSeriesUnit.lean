import CombUnipotent.LeviExtension.ChartSeriesParameter
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.LeviExtension.TransverseSeriesConstant

/-! # The parameter maps to a nonzero element of Ω -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

/-- The parameter maps to a nonzero element of Ω. -/
theorem chart_series_unit (α : Type) [Finite α] {A B J : Type} [CommRing A] [CommRing B] (v : B →+* (J → MvPowerSeries (Option α) ℂ)) (I : Ideal B) [Algebra A (B ⧸ I)] (hj : I ≤ RingHom.ker v) (i : J) (g : MvPowerSeries (Option α) ℂ →+* B) {Ω : Type} [Field Ω] [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω] (hg : common_section v g) (t : A) (ht : algebraMap A (B ⧸ I) t = Ideal.Quotient.mk I (g (MvPowerSeries.X none))) : algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω ((chartSeriesCharacter α (A := A) v I hj i) t) ≠ 0 := by
  rw [chart_series_parameter α v I hj i g hg t ht]
  intro h
  apply (transverse_series_values α).1
  apply (algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω).injective
  rw [map_zero]
  exact h

end BMSZ.Theory.LeviExtension.Effective
