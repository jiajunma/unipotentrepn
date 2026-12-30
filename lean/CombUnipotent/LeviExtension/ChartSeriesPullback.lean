import CombUnipotent.LeviExtension.ChartSeriesProjection
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.LeviExtension.TransverseSeriesConstant

/-! # Extensionality and the defining formula for θ prove pullback equality -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {A B J : Type} [CommRing A] [CommRing B]
    (v : B →+* (J → MvPowerSeries (Option α) ℂ))
    (I : Ideal B) [Algebra A (B ⧸ I)] (hj : I ≤ RingHom.ker v) (i : J)
    {C : Type} [CommRing C] [Algebra A C]

/-- Extensionality and the defining formula for θ prove pullback equality. -/
theorem chart_series_pullback (ψ : C →+* FractionRing (MvPowerSeries Unit ℂ))
    (hψ : ∀ a : A, ψ (algebraMap A C a) =
      transverse_series α ((Ideal.Quotient.lift I v (fun _ h ↦ hj h)) (algebraMap A (B ⧸ I) a) i)) :
    ψ.comp (algebraMap A C) = chartSeriesCharacter α (A := A) v I hj i := by
  ext a
  rw [RingHom.comp_apply, hψ a]
  rfl

end BMSZ.Theory.LeviExtension.Effective
