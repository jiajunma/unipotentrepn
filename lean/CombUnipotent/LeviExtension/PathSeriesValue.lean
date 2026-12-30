import CombUnipotent.LeviExtension.ChartSeriesRepresentative
import CombUnipotent.LeviExtension.ChartSeriesMatrix

/-! # The representative formula and hp determine the series value -/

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
    (δ : MvPolynomial ι ℂ →+* B)
    («λ₀» : B →+* FractionRing (MvPowerSeries Unit ℂ))

/-- The representative formula and hp determine the series value. -/
theorem path_series_value
    (hδ : ∀ p : MvPolynomial ι ℂ,
      algebraMap (MvPolynomial ι ℂ) (B ⧸ I) p =
        Ideal.Quotient.mk I (δ p))
    (hp : ∀ y : B, «λ₀» y = transverse_series α (v y i)) :
    ∀ p : MvPolynomial ι ℂ,
      chartSeriesCharacter α (A := MvPolynomial ι ℂ) v I hj i p =
        «λ₀» (δ p) := by
  intro p
  exact (chart_series_representative α v I hj i p (δ p) (hδ p)).trans
    (hp (δ p)).symm

end BMSZ.Theory.LeviExtension.Effective
