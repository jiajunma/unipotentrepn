import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- The selected sign changes by a factor of minus one. -/
theorem cube_reverse (s : ι → Bool) (i : ι) : cubeSign (cubeChange i s) i = -cubeSign s i := by
  cases h : s i <;> simp [cubeSign, cubeChange, h]

end BMSZ.Counting.Continuation.AV.Packet
