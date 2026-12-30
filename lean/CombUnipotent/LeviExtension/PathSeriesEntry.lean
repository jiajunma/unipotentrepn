import CombUnipotent.LeviExtension.PathSeriesValue
import CombUnipotent.LeviExtension.ChartSeriesMatrix
import CombUnipotent.LeviExtension.ChartSeriesRepresentative

/-! # Each dual read identifies the path-series entry with the graph-character value -/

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

/-- Each dual read identifies the path-series entry with the graph-character value. -/
theorem path_series_entry
    (hg : common_section v g)
    (hℂ : ∀ z : ℂ,
      algebraMap (MvPolynomial ι ℂ) (B ⧸ I) (MvPolynomial.C z) =
        Ideal.Quotient.mk I (g (algebraMap ℂ (MvPowerSeries (Option α) ℂ) z)))
    (hδ : ∀ p : MvPolynomial ι ℂ,
      algebraMap (MvPolynomial ι ℂ) (B ⧸ I) p = Ideal.Quotient.mk I (δ p))
    (hp : ∀ y : B, «λ₀» y = transverse_series α (v y i)) :
    ∀ l : Dual ℂ X,
      algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
          («λ₀» (δ (matrixChartPolynomial b (matrixChartEntry U (some l))))) =
        read l (chartSeriesPoint α U b (Ω := Ω) v I hj i) := by
  intro l
  have hrep :
      chartSeriesCharacter α (A := MvPolynomial ι ℂ) v I hj i
          (matrixChartPolynomial b (matrixChartEntry U (some l))) =
        transverse_series α
          (v (δ (matrixChartPolynomial b (matrixChartEntry U (some l)))) i) :=
    chart_series_representative α v I hj i _ _ (hδ _)
  have hval :
      «λ₀» (δ (matrixChartPolynomial b (matrixChartEntry U (some l)))) =
        chartSeriesCharacter α (A := MvPolynomial ι ℂ) v I hj i
          (matrixChartPolynomial b (matrixChartEntry U (some l))) :=
    (hp (δ (matrixChartPolynomial b (matrixChartEntry U (some l))))).trans hrep.symm
  have hmat := chart_series_matrix α U b (Ω := Ω) v I hj i g hg hℂ l
  exact (congrArg (fun x => algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω x) hval).trans hmat

end BMSZ.Theory.LeviExtension.Effective
