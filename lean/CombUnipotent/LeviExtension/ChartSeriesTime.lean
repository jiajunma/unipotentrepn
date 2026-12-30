import CombUnipotent.LeviExtension.ChartSeriesCompose
import CombUnipotent.LeviExtension.ChartSeriesParameter
import CombUnipotent.LeviExtension.ChartSeriesPoint
import CombUnipotent.LeviExtension.ChartSeriesScalar
import CombUnipotent.LeviExtension.ChartTensorEntries
import CombUnipotent.LeviExtension.ChartSeriesPullback

/-! # The chart time pulls back to the transverse parameter -/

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

/-- The chart time pulls back to the transverse parameter. -/
theorem chart_series_time
    (hg : common_section v g)
    (ht : algebraMap (MvPolynomial ι ℂ) (B ⧸ I) (matrixChartPolynomial b (matrixChartEntry U none)) = Ideal.Quotient.mk I (g (MvPowerSeries.X none)))
    (hψ : ∀ a : MvPolynomial ι ℂ, ψ (algebraMap (MvPolynomial ι ℂ) C a) = transverse_series α ((Ideal.Quotient.lift I v (fun _ h ↦ hj h)) (algebraMap (MvPolynomial ι ℂ) (B ⧸ I) a) i)) :
    (algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω) (ψ (algebraMap (MvPolynomial ι ℂ) C (matrixChartPolynomial b (matrixChartEntry U none)))) = (algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω) (transverse_series α (MvPowerSeries.X none)) := by
  have hψ' := chart_series_compose (α := α) (Ω := Ω) (v := v) (I := I) (hj := hj) (i := i) (ψ := ψ) (hψ := hψ)
  rw [hψ' (matrixChartPolynomial b (matrixChartEntry U none))]
  rw [chart_series_parameter α v I hj i g hg _ ht]

end BMSZ.Theory.LeviExtension.Effective
