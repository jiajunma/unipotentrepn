import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CombUnipotent.Unitary.WittFrame
import CombUnipotent.Unitary.FrameValueJoin
import CombUnipotent.Unitary.FrameValueCross

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Covariant Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The three block form agrees with the prescribed Hermitian group model. -/
theorem frame_isometry (x y : WittVec m g) :
    Q (enlarged m g) (frameMap m g x) (frameMap m g y) = wittValue g x y := by
  unfold frameMap
  rw [frame_join, frame_cross x y]
  unfold wittValue
  ring

end BMSZ.TypeA.Induction.Hermitian
