import CombUnipotent.LeviExtension.PathSeriesEntry
import CombUnipotent.LeviExtension.ChartSeriesRepresentative
import CombUnipotent.LeviExtension.ChartSeriesMatrix

/-! # Equality with the chart point is equivalent to equality of every dual coordinate -/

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

/-- Equality with the chart point is equivalent to equality of every dual coordinate. -/
theorem path_series_point [FiniteDimensional ℂ X]
    (hg : common_section v g)
    (hℂ : ∀ z : ℂ, algebraMap (MvPolynomial ι ℂ) (B ⧸ I) (MvPolynomial.C z) =
      Ideal.Quotient.mk I (g (algebraMap ℂ (MvPowerSeries (Option α) ℂ) z)))
    (hδ : ∀ p : MvPolynomial ι ℂ, algebraMap (MvPolynomial ι ℂ) (B ⧸ I) p =
      Ideal.Quotient.mk I (δ p))
    (hp : ∀ y : B, «λ₀» y = transverse_series α (v y i))
    (Y : Ω ⊗[ℂ] X) :
    chartSeriesPoint α U b (Ω := Ω) v I hj i = Y ↔
      ∀ l : Dual ℂ X,
        algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
            («λ₀» (δ (matrixChartPolynomial b (matrixChartEntry U (some l))))) =
          read l Y := by
  have hentry := path_series_entry α U b (Ω := Ω) v I hj i g δ «λ₀» hg hℂ hδ hp
  constructor
  · intro hXY l
    exact (hentry l).trans (congrArg (fun T => read l T) hXY)
  · intro hgen
    apply read_ext
    intro l
    exact (hentry l).symm.trans (hgen l)

end BMSZ.Theory.LeviExtension.Effective
