import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesSignFixed

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Changing an unused coordinate preserves the sign monomial. -/
theorem cube_outside (A : Finset ι) (s : ι → Bool) (i : ι) (hi : i ∉ A) : cubeWord A (cubeChange i s) = cubeWord A s := by
  unfold cubeWord
  refine Finset.prod_congr rfl ?_
  intro j hj
  exact cube_fixed s i j (fun h => hi (h ▸ hj))

end BMSZ.Counting.Continuation.AV.Packet
