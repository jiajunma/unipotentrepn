import CombUnipotent.LeviExtension.ChartSeriesProjection
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.LeviExtension.TransverseSeriesConstant

/-! # The representative determines the chart series value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

/-- The representative determines the chart series value. -/
theorem chart_series_representative
    (α : Type) [Finite α] {A B J : Type} [CommRing A] [CommRing B]
    (v : B →+* (J → MvPowerSeries (Option α) ℂ))
    (I : Ideal B) [Algebra A (B ⧸ I)] (hj : I ≤ RingHom.ker v) (i : J)
    (a : A) (b : B)
    (ha : algebraMap A (B ⧸ I) a = Ideal.Quotient.mk I b) :
    chartSeriesCharacter α (A := A) v I hj i a =
      transverse_series α (v b i) := by
  change transverse_series α
      ((Ideal.Quotient.lift I v (fun _ h ↦ hj h))
        (algebraMap A (B ⧸ I) a) i) =
    transverse_series α (v b i)
  rw [ha]
  rfl

end BMSZ.Theory.LeviExtension.Effective
