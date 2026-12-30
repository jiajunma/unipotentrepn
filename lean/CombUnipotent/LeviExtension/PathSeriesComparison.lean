import CombUnipotent.LeviExtension.PathSeriesPoint
import CombUnipotent.LeviExtension.ChartSeriesMatrix

/-! # Each chart series point agrees with its prescribed tensor -/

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
    (I : Ideal B) [Algebra (MvPolynomial ι ℂ) (B ⧸ I)] (hj : I ≤ RingHom.ker v)
    [IsScalarTower ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    (g : MvPowerSeries (Option α) ℂ →+* B)
    (δ : MvPolynomial ι ℂ →+* B)
    {D : Type} («λ₀» : D → B →+* FractionRing (MvPowerSeries Unit ℂ))

/-- Each chart series point agrees with its prescribed tensor. -/
theorem path_series_comparison [FiniteDimensional ℂ X] (hg : common_section v g)
    (hℂ : ∀ z : ℂ, algebraMap (MvPolynomial ι ℂ) (B ⧸ I) (MvPolynomial.C z) = Ideal.Quotient.mk I (g (algebraMap ℂ (MvPowerSeries (Option α) ℂ) z)))
    (hδ : ∀ p : MvPolynomial ι ℂ, algebraMap (MvPolynomial ι ℂ) (B ⧸ I) p = Ideal.Quotient.mk I (δ p))
    (e : D ≃ J)
    (hp : ∀ (a : D) (y : B), «λ₀» a y = transverse_series α (v y (e a)))
    (Y : D → Ω ⊗[ℂ] X)
    (hY : ∀ (a : D) (l : Dual ℂ X), algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω («λ₀» a (δ (matrixChartPolynomial b (matrixChartEntry U (some l))))) = read l (Y a)) :
    ∀ a : D, chartSeriesPoint α U b (Ω := Ω) v I hj (e a) = Y a := by
  intro a
  exact (path_series_point α U b (Ω := Ω) v I hj (e a) g δ («λ₀» a) hg hℂ hδ (hp a) (Y a)).mpr (hY a)

end BMSZ.Theory.LeviExtension.Effective
