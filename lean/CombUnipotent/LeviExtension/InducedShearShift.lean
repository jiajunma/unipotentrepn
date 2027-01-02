import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedShearModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology

variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {κ ι H : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Group H]

/-- A pair of central reflections is the shear by the full shift. -/
theorem levi_frame_shift (T : E →ₗ[ℝ] W) (x : E) (z : W) : radicalShear T (x,z) = (x,z + T x) := by
  change (x, T x - ((0 : W) - z)) = (x, z + T x)
  rw [zero_sub, sub_neg_eq_add, add_comm]

end BMSZ.Theory.LeviExtension
