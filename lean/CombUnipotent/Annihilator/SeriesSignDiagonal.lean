import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesSignSquare

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- The product of two identical monomials is one. -/
theorem cube_diagonal (A : Finset ι) (s : ι → Bool) : cubeWord A s * cubeWord A s = 1 := by
  unfold cubeWord
  rw [← Finset.prod_mul_distrib]
  simp [cube_square]

end BMSZ.Counting.Continuation.AV.Packet
