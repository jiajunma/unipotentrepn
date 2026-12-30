import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzCompact
import CombUnipotent.Theory.JAMSUnitaryKernel
import CombUnipotent.Theory.JAMSUnitaryLines
import CombUnipotent.Theory.JAMSDefinite
import CombUnipotent.Fock.OppositionPhase
import Mathlib.Analysis.Normed.Operator.Mul

/-! # A two-sided matrix size on the signed unitary groups -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Analysis.OpenCell.Induction UnitaryFock UnitaryFock.Covariant
open UnitaryFock.Covariant.Signature
open scoped Matrix.Norms.Operator

/-- The real linear action by left multiplication, forgetting the phase. -/
def signedRegular (g : GroupLabel) : Signature.group g →* (Sq g →L[ℝ] Sq g) where
  toFun x := ContinuousLinearMap.mul ℝ (Sq g) (Signature.projection g x)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro A
    change Signature.projection g 1 * A = A
    rw [map_one, one_mul]
  map_mul' x y := by
    apply ContinuousLinearMap.ext
    intro A
    change Signature.projection g (x * y) * A =
      Signature.projection g x * (Signature.projection g y * A)
    rw [map_mul, mul_assoc]

/-- A positive inverse power of the size of a representation and its inverse. -/
def inverseSize {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (B : H →* (D →L[ℝ] D)) (m : ℕ) (x : H) : ℝ := (Packing.size B x ^ m)⁻¹

end BMSZ.Theory.Paper.JAMS
