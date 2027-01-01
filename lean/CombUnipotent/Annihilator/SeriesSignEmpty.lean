import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- The empty assignment has constant sign. -/
theorem cube_empty (s : ι → Bool) : cubeWord (∅ : Finset ι) s = 1 := by
  simp [cubeWord]

end BMSZ.Counting.Continuation.AV.Packet
