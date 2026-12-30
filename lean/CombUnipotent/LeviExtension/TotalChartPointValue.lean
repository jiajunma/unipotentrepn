import CombUnipotent.LeviExtension.TotalChartConstantValue
import CombUnipotent.LeviExtension.TotalChartParameterValue
import CombUnipotent.LeviExtension.TotalChartMatrixValue
import CombUnipotent.LeviExtension.TransverseRingPoint
import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.TotalParameterUnit

/-! # The induced parameter ring homomorphism evaluates by totalValue -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- The induced parameter ring homomorphism evaluates by totalValue. -/
theorem total_chart_point_value
    (θ : MvPolynomial ι ℂ →+* Ω)
    (x : Ω ⊗[ℂ] X) (c₀ : Ω)
    (hℂ : ∀ z : ℂ, θ (MvPolynomial.C z) = algebraMap ℂ Ω z)
    (hc : θ (matrixChartPolynomial b (matrixChartEntry U none)) = c₀)
    (hx : ∀ l : Dual ℂ X, θ (matrixChartPolynomial b (matrixChartEntry U (some l))) = read l x) :
    ∀ p : MvPolynomial (Option (Dual ℂ X)) ℂ,
      θ ((matrixChartPresentation U b) p) = MvPolynomial.aeval (totalValue x c₀) p := by
  refine transverse_ring_point x c₀ (θ.comp (matrixChartPresentation U b).toRingHom) ?_ ?_ ?_
  · intro z
    change θ ((matrixChartPresentation U b) (MvPolynomial.C z)) = algebraMap ℂ Ω z
    exact total_chart_constant_value U b θ hℂ z
  · change θ ((matrixChartPresentation U b) (MvPolynomial.X none)) = c₀
    exact total_chart_parameter_value U b θ c₀ hc
  · intro l
    change θ ((matrixChartPresentation U b) (MvPolynomial.X (some l))) = read l x
    exact total_chart_matrix_value U b θ x hx l

end BMSZ.Theory.LeviExtension.Effective
