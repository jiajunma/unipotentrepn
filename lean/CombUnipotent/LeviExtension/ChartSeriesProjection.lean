import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.LeviExtension.TransverseSeriesConstant

/-! # The character value is the transverse series of the i-th coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {A B J : Type} [CommRing A] [CommRing B]
    (v : B →+* (J → MvPowerSeries (Option α) ℂ))
    (I : Ideal B) [Algebra A (B ⧸ I)] (hj : I ≤ RingHom.ker v) (i : J)

/-- The character value is the transverse series of the i-th coordinate. -/
theorem chart_series_projection (a : A) :
    chartSeriesCharacter α (A := A) v I hj i a =
      transverse_series α
        ((Ideal.Quotient.lift I v (fun _ h ↦ hj h)) (algebraMap A (B ⧸ I) a) i) := by rfl

end BMSZ.Theory.LeviExtension.Effective
