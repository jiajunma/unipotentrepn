import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedShearModel
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology

variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {κ ι H : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Group H]

/-- An orthonormal trace coordinate is the real basis coordinate on the tangent. -/
theorem levi_frame_coordinate (X Z : Submodule ℝ (Matrix κ κ ℂ)) (b : Module.Basis ι ℝ (X × Z)) (N : ι → Matrix κ κ ℂ) (hn : ∀ i, N i = radicalTangent X Z (b i)) (ho : ∀ i j, realFrameEntry (N i) (N j) = if i = j then 1 else 0) (i : ι) : (radicalCoordinate (N i)).comp (radicalTangent X Z) = b.coord i := by
  apply b.ext
  intro j
  rw [LinearMap.comp_apply, ← hn j]
  change realFrameEntry (N i) (N j) = b.repr (b j) i
  rw [ho i j, b.repr_self_apply j i]
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

end BMSZ.Theory.LeviExtension
