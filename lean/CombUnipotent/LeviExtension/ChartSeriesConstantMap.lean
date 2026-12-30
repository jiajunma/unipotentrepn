import CombUnipotent.LeviExtension.ChartSeriesScalar
import CombUnipotent.LeviExtension.ChartSeriesPoint
import CombUnipotent.LeviExtension.ChartSeriesParameter
import CombUnipotent.LeviExtension.ChartTensorEntries

/-! # Scalar constants pull back to polynomial constants -/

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

/-- Scalar constants pull back to polynomial constants. -/
theorem chart_series_constant_map
    (hg : common_section v g)
    (hℂ : ∀ z : ℂ, algebraMap (MvPolynomial ι ℂ) (B ⧸ I) (MvPolynomial.C z) = Ideal.Quotient.mk I (g (algebraMap ℂ (MvPowerSeries (Option α) ℂ) z))) :
    ∀ z : ℂ, algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω ((chartSeriesCharacter α (A := MvPolynomial ι ℂ) v I hj i) (MvPolynomial.C z)) = algebraMap ℂ Ω z := by
  intro z
  have hℂ' : ∀ w : ℂ, algebraMap (MvPolynomial ι ℂ) (B ⧸ I)
      (algebraMap ℂ (MvPolynomial ι ℂ) w) =
      Ideal.Quotient.mk I
        (g (algebraMap ℂ (MvPowerSeries (Option α) ℂ) w)) := by
    simpa only [MvPolynomial.algebraMap_eq] using hℂ
  simpa only [MvPolynomial.algebraMap_eq] using
    (chart_series_scalar (A := MvPolynomial ι ℂ) (Ω := Ω)
      α v I hj i g hg hℂ' z)

end BMSZ.Theory.LeviExtension.Effective
