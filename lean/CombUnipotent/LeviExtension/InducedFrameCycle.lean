import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- Cycle a single diagonal pairing. -/
theorem adjointFrame_diagonal (U : Matrix κ κ ℂ) (M : Matrix κ κ ℂ) :
    realFrameEntry M (U * M - M * U) =
      (Matrix.trace (U * (M * Mᴴ - Mᴴ * M))).re := by
  unfold realFrameEntry
  apply congrArg Complex.re
  simp only [Matrix.mul_sub, Matrix.trace_sub]
  rw [Matrix.trace_mul_comm Mᴴ (U * M), ← Matrix.trace_mul_cycle' Mᴴ M U]
  simp only [Matrix.mul_assoc]

end BMSZ.Theory.LeviExtension
