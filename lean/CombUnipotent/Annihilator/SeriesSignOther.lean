import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesSignOrthogonal

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Reading a different sign monomial gives zero. -/
theorem cube_other (A B : Finset ι) (hne : A ≠ B) : cubeRead A (cubeWord B) = 0 := by
  unfold cubeRead
  rw [cube_orthogonal A B hne, mul_zero]

end BMSZ.Counting.Continuation.AV.Packet
