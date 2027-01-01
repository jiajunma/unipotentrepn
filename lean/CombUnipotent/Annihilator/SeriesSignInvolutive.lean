import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Changing one sign is an involution. -/
theorem cube_involutive (i : ι) : Function.Involutive (cubeChange i) := by
  intro s
  funext j
  by_cases h : j = i
  · simp [cubeChange, h]
  · simp [cubeChange, h]

end BMSZ.Counting.Continuation.AV.Packet
