import CombUnipotent.LeviExtension.MatrixChartDecomposition
import CombUnipotent.LeviExtension.MatrixChartLift
import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Lift the coordinate functional through a dual extension and a two-variable lifting polynomial -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))

/-- Lift the coordinate functional through a dual extension and a two-variable lifting polynomial. -/
theorem matrix_chart_cover (i : ι) : ∃ p : MvPolynomial (Option (Dual ℂ X)) ℂ, matrixChartPresentation U b p = MvPolynomial.X i := by
  obtain ⟨l, a, h⟩ := matrix_chart_decomposition U ((LinearMap.proj i).comp b.toLinearMap)
  refine ⟨MvPolynomial.X (some l) + MvPolynomial.C a * MvPolynomial.X none, ?_⟩
  rw [matrix_chart_lift U b l a, ← h]
  exact matrix_chart_base b i

end BMSZ.Theory.LeviExtension.Effective
