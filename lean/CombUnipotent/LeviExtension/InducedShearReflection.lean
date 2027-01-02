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

/-- The central reflection is an involution. -/
theorem levi_frame_reflection (T : E →ₗ[ℝ] W) :
    (radicalReflection T).comp (radicalReflection T) = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨x, z⟩
  change (x, T x - (T x - z)) = (x, z)
  rw [sub_sub_cancel]

end BMSZ.Theory.LeviExtension
