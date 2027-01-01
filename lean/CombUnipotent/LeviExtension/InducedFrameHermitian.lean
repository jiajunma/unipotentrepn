import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- The trace matrix is Hermitian. -/
theorem adjointTraceMatrix_hermitian [Fintype ι] (N : ι → Matrix κ κ ℂ) : (adjointTraceMatrix N)ᴴ = adjointTraceMatrix N := by
  simp only [adjointTraceMatrix, Matrix.conjTranspose_sum, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

end BMSZ.Theory.LeviExtension
