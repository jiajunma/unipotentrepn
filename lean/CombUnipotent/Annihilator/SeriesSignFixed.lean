import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Every other sign is fixed. -/
theorem cube_fixed (s : ι → Bool) (i j : ι) (h : j ≠ i) : cubeSign (cubeChange i s) j = cubeSign s j := by
  simp [cubeSign, cubeChange, h]

end BMSZ.Counting.Continuation.AV.Packet
