import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # A functional on U × ℂ is determined by its restriction and its value at (0,1) -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)

/-- A functional on U × ℂ is determined by its restriction and its value at (0,1). -/
theorem matrix_chart_components (L : Dual ℂ (↥U × ℂ)) (l : Dual ℂ X)
    (hl : l.comp U.subtype = L.comp (LinearMap.inl ℂ ↥U ℂ)) :
    L = matrixChartEntry U (some l) + L (0, 1) • matrixChartEntry U none := by
  apply LinearMap.ext
  rintro ⟨y, t⟩
  have hpair : (y, t) = (y, 0) + t • ((0, 1) : ↥U × ℂ) := by
    ext <;> simp
  have hrest : l (U.subtype y) = L (y, 0) := by
    have h := DFunLike.congr_fun hl y
    simpa using h
  have hL : L (y, t) = L (y, 0) + t * L (0, 1) := by
    calc
      L (y, t) = L ((y, 0) + t • ((0, 1) : ↥U × ℂ)) :=
        congrArg (fun q => L q) hpair
      _ = L (y, 0) + t • L (0, 1) := by
        rw [map_add, map_smul]
      _ = L (y, 0) + t * L (0, 1) := by
        rw [smul_eq_mul]
  calc
    L (y, t) = L (y, 0) + t * L (0, 1) := hL
    _ = l (U.subtype y) + L (0, 1) * t := by
      rw [← hrest, mul_comm t (L (0, 1))]
    _ = (matrixChartEntry U (some l) + L (0, 1) • matrixChartEntry U none) (y, t) := by
      simp [matrixChartEntry, smul_eq_mul]

end BMSZ.Theory.LeviExtension.Effective
