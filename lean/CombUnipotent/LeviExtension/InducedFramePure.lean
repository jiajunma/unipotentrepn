import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- Complex trace of a skew factor times a Hermitian one. -/
theorem frame_skew_trace (X : Matrix κ κ ℂ) (D : Matrix κ κ ℂ) (hx : Xᴴ = -X) (hd : Dᴴ = D) :
    star (Matrix.trace (X * D)) = - Matrix.trace (X * D) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hd, hx, mul_neg,
    Matrix.trace_neg, Matrix.trace_mul_comm D X]

end BMSZ.Theory.LeviExtension
