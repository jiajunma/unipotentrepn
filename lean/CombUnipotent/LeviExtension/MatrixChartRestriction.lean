import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The retraction makes the restricted entry indistinguishable from the original functional on U -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    {D : Type} [CommRing D] [Algebra ℂ D]

/-- The retraction makes the restricted entry indistinguishable from the original functional on U. -/
theorem matrix_chart_restriction
    (p : X →ₗ[ℂ] ↥U) (hp : p.comp U.subtype = LinearMap.id)
    (w : Dual ℂ X →ₗ[ℂ] D)
    (hw : ∀ l : Dual ℂ X, (∀ y : ↥U, l (y : X) = 0) → w l = 0)
    (l : Dual ℂ X) :
    w ((matrixChartEntry U (some l)).comp ((LinearMap.inl ℂ ↥U ℂ).comp p)) = w l := by
  have hA : ∀ y : ↥U,
      (((matrixChartEntry U (some l)).comp ((LinearMap.inl ℂ ↥U ℂ).comp p)) - l) (y : X) = 0 := by
    intro y
    have hpy : p (y : X) = y := by
      have h := DFunLike.congr_fun hp y
      change p (y : X) = y at h
      exact h
    change l (U.subtype (p (y : X))) - l (y : X) = 0
    rw [hpy]
    exact sub_self _
  have hzero := hw _ hA
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

end BMSZ.Theory.LeviExtension.Effective
