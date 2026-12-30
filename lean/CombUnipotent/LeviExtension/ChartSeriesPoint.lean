import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.LeviExtension.ChartTensorPoint

/-! # The ambient matrix of a completed graph over the transverse field extension -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {X ι : Type} [AddCommGroup X] [Module ℂ X]
    (U : Submodule ℂ X) [Fintype ι] [DecidableEq ι]
    (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {B J Ω : Type} [CommRing B] [Field Ω] [Algebra ℂ Ω]
    [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    (v : B →+* (J → MvPowerSeries (Option α) ℂ))
    (I : Ideal B) [Algebra (MvPolynomial ι ℂ) (B ⧸ I)] (hj : I ≤ RingHom.ker v) (i : J)

/-- The ambient matrix of a completed graph over the transverse field extension. -/
def chartSeriesPoint : Ω ⊗[ℂ] X :=
  chartTensorPoint U b
    ((algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω).comp
      (chartSeriesCharacter α (A := MvPolynomial ι ℂ) v I hj i))

end BMSZ.Theory.LeviExtension.Effective
