import CombUnipotent.LeviExtension.FormalGraphSeries

/-! # Restriction of a transverse graph character to the affine coordinate ring -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {A B J : Type} [CommRing A] [CommRing B]
    (v : B →+* (J → MvPowerSeries (Option α) ℂ))
    (I : Ideal B) [Algebra A (B ⧸ I)] (hj : I ≤ RingHom.ker v) (i : J)

/-- Restriction of a transverse graph character to the affine coordinate ring. -/
def chartSeriesCharacter : A →+* FractionRing (MvPowerSeries Unit ℂ) :=
  (transverse_series α).comp
    ((Pi.evalRingHom _ i).comp
      ((Ideal.Quotient.lift I v (fun _ h ↦ hj h)).comp (algebraMap A (B ⧸ I))))

end BMSZ.Theory.LeviExtension.Effective
