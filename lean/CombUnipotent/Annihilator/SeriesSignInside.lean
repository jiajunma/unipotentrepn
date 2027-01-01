import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesSignDecompose
import CombUnipotent.Annihilator.SeriesSignReverse
import CombUnipotent.Annihilator.SeriesSignOutside

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Changing a used coordinate negates the sign monomial. -/
theorem cube_inside (A : Finset ι) (s : ι → Bool) (i : ι) (hi : i ∈ A) : cubeWord A (cubeChange i s) = -cubeWord A s := by
  rw [cube_decompose A (cubeChange i s) i hi, cube_reverse s i,
    cube_outside (A.erase i) s i (Finset.notMem_erase i A),
    cube_decompose A s i hi, neg_mul]

end BMSZ.Counting.Continuation.AV.Packet
