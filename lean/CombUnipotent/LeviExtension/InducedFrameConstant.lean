import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- Each entry of a constant matrix has derivative zero. -/
theorem frame_constant_derivative (M : Matrix κ κ ℂ) (i j : κ) :
    HasDerivAt (fun t : ℝ => M i j) ((0 : Matrix κ κ ℂ) i j) 0 := by
  simpa using hasDerivAt_const (0 : ℝ) (M i j)

end BMSZ.Theory.LeviExtension
