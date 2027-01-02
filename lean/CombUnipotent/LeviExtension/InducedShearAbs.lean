import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedShearReflection
import CombUnipotent.LeviExtension.InducedShearModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology

variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {κ ι H : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Group H]

/-- The real central reflection has determinant of absolute value one. -/
theorem levi_frame_abs (T : E →ₗ[ℝ] W) :
    |LinearMap.det (radicalReflection T)| = 1 := by
  have h := congrArg (fun f : Module.End ℝ (E × W) => LinearMap.det f) (levi_frame_reflection T)
  rw [LinearMap.det_comp, LinearMap.det_id] at h
  rcases mul_self_eq_one_iff.mp h with h | h <;> simp [h]

end BMSZ.Theory.LeviExtension
