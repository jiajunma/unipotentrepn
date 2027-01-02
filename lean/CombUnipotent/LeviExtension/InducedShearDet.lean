import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedShearAbs
import CombUnipotent.LeviExtension.InducedShearModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology

variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {κ ι H : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Group H]

/-- The central shear does not change the absolute determinant of a linear action. -/
theorem levi_frame_det (T : E →ₗ[ℝ] W) (A : (E × W) ≃ₗ[ℝ] (E × W)) : |LinearMap.det (A.toLinearMap.comp (radicalShear T))| = |LinearMap.det A.toLinearMap| := by
  simp only [radicalShear, LinearMap.det_comp, abs_mul, levi_frame_abs T,
    levi_frame_abs (0 : E →ₗ[ℝ] W), one_mul, mul_one]

end BMSZ.Theory.LeviExtension
