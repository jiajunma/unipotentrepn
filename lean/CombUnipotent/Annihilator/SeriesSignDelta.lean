import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesSignSelf
import CombUnipotent.Annihilator.SeriesSignOther

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Coefficient extraction on a single monomial. -/
theorem cube_delta (A B : Finset ι) : cubeRead A (cubeWord B) = if A = B then 1 else 0 := by
  by_cases h : A = B
  · subst B
    simp [cube_self]
  · rw [cube_other A B h, if_neg h]

end BMSZ.Counting.Continuation.AV.Packet
