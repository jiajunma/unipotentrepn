import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesSignCancel
import CombUnipotent.Annihilator.SeriesSignInside
import CombUnipotent.Annihilator.SeriesSignOutside

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- An unmatched negative axis forces zero correlation. -/
theorem cube_mismatch (A B : Finset ι) (i : ι) (ha : i ∈ A) (hb : i ∉ B) :
    (∑ s : ι → Bool, cubeWord A s * cubeWord B s) = 0 := by
  refine cube_cancel i (fun s ↦ cubeWord A s * cubeWord B s) ?_
  intro s
  rw [cube_inside A s i ha, cube_outside B s i hb, neg_mul]

end BMSZ.Counting.Continuation.AV.Packet
