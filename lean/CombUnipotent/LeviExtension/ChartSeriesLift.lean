import CombUnipotent.LeviExtension.ChartSeriesCompose
import CombUnipotent.LeviExtension.ChartSeriesConstantMap
import CombUnipotent.LeviExtension.ChartSeriesPoint
import CombUnipotent.LeviExtension.ChartSeriesScalar
import CombUnipotent.LeviExtension.ChartSeriesParameter
import CombUnipotent.LeviExtension.ChartTensorEntries
import CombUnipotent.LeviExtension.ChartSeriesPullback

/-! # Reduce the scalar identity to the common-section scalar formula -/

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

/-- Reduce the scalar identity to the common-section scalar formula. -/
theorem chart_series_lift
    (hg : common_section v g)
    (hℂ : ∀ z : ℂ, algebraMap (MvPolynomial ι ℂ) (B ⧸ I) (MvPolynomial.C z) = Ideal.Quotient.mk I (g (algebraMap ℂ (MvPowerSeries (Option α) ℂ) z)))
    (hψ : ∀ a : MvPolynomial ι ℂ, ψ (algebraMap (MvPolynomial ι ℂ) C a) = transverse_series α ((Ideal.Quotient.lift I v (fun _ h ↦ hj h)) (algebraMap (MvPolynomial ι ℂ) (B ⧸ I) a) i)) :
    ∀ z : ℂ, algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω (ψ (algebraMap (MvPolynomial ι ℂ) C (MvPolynomial.C z))) = algebraMap ℂ Ω z := by
  intro z
  have h₁ := chart_series_compose (α := α) (Ω := Ω) (v := v) (I := I)
    (hj := hj) (i := i) (ψ := ψ) (hψ := hψ)
  exact (h₁ (MvPolynomial.C z)).trans
    (chart_series_constant_map (α := α) (Ω := Ω) (v := v) (I := I)
      (hj := hj) (i := i) (g := g) (hg := hg) (hℂ := hℂ) z)

end BMSZ.Theory.LeviExtension.Effective
