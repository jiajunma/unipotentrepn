import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Each sign has square one. -/
theorem cube_square (s : ι → Bool) (i : ι) : cubeSign s i * cubeSign s i = 1 := by
  unfold cubeSign
  split <;> simp

end BMSZ.Counting.Continuation.AV.Packet
