import CombUnipotent.LeviExtension.TotalChartPointValue
import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.TransverseRingPoint
import CombUnipotent.LeviExtension.TotalParameterUnit

/-! # Specialize the transverse ring-point formula to the induced field character -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    {C F : Type} [CommRing C] [Algebra (MvPolynomial ι ℂ) C] [Field F] [Algebra F Ω]

/-- Specialize the transverse ring-point formula to the induced field character. -/
theorem total_chart_field (ψ : C →+* F) (x : Ω ⊗[ℂ] X) (c₀ : Ω)
    (hℂ : ∀ z : ℂ, algebraMap F Ω (ψ (algebraMap (MvPolynomial ι ℂ) C (MvPolynomial.C z))) = algebraMap ℂ Ω z)
    (hc : algebraMap F Ω (ψ (algebraMap (MvPolynomial ι ℂ) C (matrixChartPolynomial b (matrixChartEntry U none)))) = c₀)
    (hx : ∀ l : Dual ℂ X, algebraMap F Ω (ψ (algebraMap (MvPolynomial ι ℂ) C (matrixChartPolynomial b (matrixChartEntry U (some l))))) = read l x) :
    ∀ p : MvPolynomial (Option (Dual ℂ X)) ℂ,
      algebraMap F Ω (ψ (algebraMap (MvPolynomial ι ℂ) C (matrixChartPresentation U b p))) =
        MvPolynomial.aeval (totalValue x c₀) p := by
  have h := total_chart_point_value U b
    ((algebraMap F Ω).comp (ψ.comp (algebraMap (MvPolynomial ι ℂ) C)))
    x c₀
    (by
      intro z
      simpa only [RingHom.comp_apply] using hℂ z)
    (by
      simpa only [RingHom.comp_apply] using hc)
    (by
      intro l
      simpa only [RingHom.comp_apply] using hx l)
  intro p
  simpa only [RingHom.comp_apply] using h p

end BMSZ.Theory.LeviExtension.Effective
