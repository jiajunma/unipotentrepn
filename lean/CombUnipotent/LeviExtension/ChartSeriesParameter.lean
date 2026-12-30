import CombUnipotent.LeviExtension.ChartSeriesValue
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.LeviExtension.TransverseSeriesConstant

/-! # The parameter maps to its transverse series -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {A B J : Type} [CommRing A] [CommRing B]
    (v : B →+* (J → MvPowerSeries (Option α) ℂ))
    (I : Ideal B) [Algebra A (B ⧸ I)] (hj : I ≤ RingHom.ker v) (i : J)
    (g : MvPowerSeries (Option α) ℂ →+* B)

/-- The parameter maps to its transverse series. -/
theorem chart_series_parameter (hg : common_section v g) (t : A) (ht : algebraMap A (B ⧸ I) t = Ideal.Quotient.mk I (g (MvPowerSeries.X none))) :
    (chartSeriesCharacter α (A := A) v I hj i) t = transverse_series α (MvPowerSeries.X none) := by
  change transverse_series α
    ((Ideal.Quotient.lift I v (fun _ h ↦ hj h)) (algebraMap A (B ⧸ I) t) i) = _
  rw [ht]
  change transverse_series α (v (g (MvPowerSeries.X none)) i) = _
  exact congrArg (transverse_series α) (hg (MvPowerSeries.X none) i)

end BMSZ.Theory.LeviExtension.Effective
