import CombUnipotent.LeviExtension.MatrixChartCover
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The matrix chart presentation is surjective -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))

/-- The matrix chart presentation is surjective. -/
theorem matrix_chart_surjective : Function.Surjective (matrixChartPresentation U b) := by
  intro P
  induction P using MvPolynomial.induction_on with
  | C c =>
      refine ⟨MvPolynomial.C c, ?_⟩
      simpa using (matrixChartPresentation U b).commutes c
  | add P Q ihP ihQ =>
      obtain ⟨Q₁, hQ₁⟩ := ihP
      obtain ⟨Q₂, hQ₂⟩ := ihQ
      refine ⟨Q₁ + Q₂, ?_⟩
      rw [map_add, hQ₁, hQ₂]
  | mul_X P i ihP =>
      obtain ⟨Q, hQ⟩ := ihP
      obtain ⟨Q', hQ'⟩ := matrix_chart_cover U b i
      refine ⟨Q * Q', ?_⟩
      rw [map_mul, hQ, hQ']

end BMSZ.Theory.LeviExtension.Effective
