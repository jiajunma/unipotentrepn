import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.TransverseRingPoint
import CombUnipotent.LeviExtension.TotalParameterUnit

/-! # Evaluate the presentation on each matrix variable using its parameter map -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Evaluate the presentation on each matrix variable using its parameter map. -/
theorem total_chart_matrix_value
    {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι]
    (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (θ : MvPolynomial ι ℂ →+* Ω) (x : Ω ⊗[ℂ] X)
    (hx : ∀ l : Dual ℂ X,
      θ (matrixChartPolynomial b (matrixChartEntry U (some l))) = read l x) :
    ∀ l : Dual ℂ X,
      θ (matrixChartPresentation U b (MvPolynomial.X (some l))) = read l x := by
  intro l
  exact (congrArg (fun p => θ p) (matrix_chart_parameter_map U b (some l))).trans (hx l)

end BMSZ.Theory.LeviExtension.Effective
