import CombUnipotent.LeviExtension.ChartSeriesConstantMap
import CombUnipotent.LeviExtension.ChartTensorEntries
import CombUnipotent.LeviExtension.ChartSeriesPoint
import CombUnipotent.LeviExtension.ChartSeriesScalar
import CombUnipotent.LeviExtension.ChartSeriesParameter

/-! # The matrix entry evaluation gives the coordinate formula -/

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

/-- The matrix entry evaluation gives the coordinate formula. -/
theorem chart_series_matrix
    (hg : common_section v g)
    (hℂ : ∀ z : ℂ, algebraMap (MvPolynomial ι ℂ) (B ⧸ I) (MvPolynomial.C z) =
      Ideal.Quotient.mk I (g (algebraMap ℂ (MvPowerSeries (Option α) ℂ) z))) :
    ∀ l : Dual ℂ X,
      algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
        (chartSeriesCharacter α (A := MvPolynomial ι ℂ) v I hj i
          (matrixChartPolynomial b (matrixChartEntry U (some l)))) =
        read l (chartSeriesPoint α U b (Ω := Ω) v I hj i) := by
  intro l
  let χ : MvPolynomial ι ℂ →+* Ω :=
    (algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω).comp
      (chartSeriesCharacter α (A := MvPolynomial ι ℂ) v I hj i)
  have hχ : ∀ z : ℂ, χ (MvPolynomial.C z) = algebraMap ℂ Ω z := by
    intro z
    change algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
      (chartSeriesCharacter α (A := MvPolynomial ι ℂ) v I hj i
        (MvPolynomial.C z)) = algebraMap ℂ Ω z
    exact chart_series_constant_map (α := α) (Ω := Ω) (v := v) (I := I)
      (hj := hj) (i := i) (g := g) hg hℂ z
  exact chart_tensor_entries U b χ hχ l

end BMSZ.Theory.LeviExtension.Effective
