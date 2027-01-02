import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedBasisScalar
import CombUnipotent.LeviExtension.InducedBasisModel
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology RealInnerProductSpace
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The real Euclidean inner product of the tuples is the real trace pairing. -/
theorem levi_basis_trace (A B : Matrix κ κ ℂ) : inner ℝ (radicalEuclidean κ A) (radicalEuclidean κ B) = realFrameEntry A B := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  change (∑ i, ∑ j, inner ℝ (A j i) (B j i)) = _
  simp only [levi_basis_scalar, realFrameEntry, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]

end BMSZ.Theory.LeviExtension
