import CombUnipotent.LeviExtension.FormalPointLinear
import CombUnipotent.LeviExtension.MatrixChartValue
import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.MatrixDualReadAdd
import CombUnipotent.LeviExtension.MatrixDualReadScalar

/-! # A formal point yields the required chart algebra homomorphism -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X S R ι : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    [Fintype ι] [DecidableEq ι] (b : X ≃ₗ[ℂ] (ι → ℂ)) (t : S ⊗[ℂ] X)

/-- A formal point yields the required chart algebra homomorphism. -/
theorem formal_point_chart (b : X ≃ₗ[ℂ] (ι → ℂ)) (t : S ⊗[ℂ] X) : ∃ q : MvPolynomial ι ℂ →ₐ[ℂ] S, ∀ l : Dual ℂ X, q (matrixChartPolynomial b l) = read l t := by
  obtain ⟨d, hd⟩ := formal_point_linear t
  refine ⟨matrixChartEvaluation b d, ?_⟩
  intro l
  exact (matrix_chart_value b d l).trans (hd l)

end BMSZ.Theory.LeviExtension.Effective
