import CombUnipotent.LeviExtension.ChartSeriesRepresentative
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.LeviExtension.TransverseSeriesConstant

/-! # Evaluate the induced character at the prescribed quotient representative -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {A B J : Type} [CommRing A] [CommRing B]
    (v : B →+* (J → MvPowerSeries (Option α) ℂ))
    (I : Ideal B) [Algebra A (B ⧸ I)] (hj : I ≤ RingHom.ker v) (i : J)
    (g : MvPowerSeries (Option α) ℂ →+* B)

/-- Evaluate the induced character at the prescribed quotient representative. -/
theorem chart_series_value (hg : common_section v g) (a : A) (r : MvPowerSeries (Option α) ℂ) (ha : algebraMap A (B ⧸ I) a = Ideal.Quotient.mk I (g r)) : (chartSeriesCharacter α (A := A) v I hj i) a = transverse_series α r := by
  calc
    _ = transverse_series α (v (g r) i) :=
      chart_series_representative α v I hj i a (g r) ha
    _ = _ := by rw [hg r i]

end BMSZ.Theory.LeviExtension.Effective
