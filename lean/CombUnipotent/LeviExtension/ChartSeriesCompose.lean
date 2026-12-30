import CombUnipotent.LeviExtension.ChartSeriesPullback
import CombUnipotent.LeviExtension.ChartSeriesPoint
import CombUnipotent.LeviExtension.ChartSeriesScalar
import CombUnipotent.LeviExtension.ChartSeriesParameter
import CombUnipotent.LeviExtension.ChartTensorEntries

/-! # The pullback character identity composes with j -/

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
    [IsScalarTower ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    (g : MvPowerSeries (Option α) ℂ →+* B)
    {C : Type} [CommRing C] [Algebra (MvPolynomial ι ℂ) C]
    (ψ : C →+* FractionRing (MvPowerSeries Unit ℂ))

/-- The pullback character identity composes with j. -/
theorem chart_series_compose
    (hψ : ∀ a : MvPolynomial ι ℂ, ψ (algebraMap (MvPolynomial ι ℂ) C a) = transverse_series α ((Ideal.Quotient.lift I v (fun _ h ↦ hj h)) (algebraMap (MvPolynomial ι ℂ) (B ⧸ I) a) i)) :
    ∀ a : MvPolynomial ι ℂ, algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω (ψ (algebraMap (MvPolynomial ι ℂ) C a)) = algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω (chartSeriesCharacter α (A := MvPolynomial ι ℂ) v I hj i a) := by
  intro a
  apply congrArg (algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω)
  have h := congrArg
    (fun f : MvPolynomial ι ℂ →+* FractionRing (MvPowerSeries Unit ℂ) => f a)
    (chart_series_pullback (α := α) (v := v) (I := I) (hj := hj) (i := i) ψ hψ)
  simpa only [RingHom.comp_apply] using h

end BMSZ.Theory.LeviExtension.Effective
