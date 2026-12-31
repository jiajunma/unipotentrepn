import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CombUnipotent.Unitary.WittFrame
import CombUnipotent.Unitary.FrameValueLeft
import CombUnipotent.Unitary.FrameValueRight
import CombUnipotent.Unitary.FrameValueLeftRest
import CombUnipotent.Unitary.FrameValueRightRest
import CombUnipotent.Unitary.FrameValueFirst
import CombUnipotent.Unitary.FrameValueLast

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Covariant Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- Reading the signature frame recovers all three blocks. -/
theorem frame_inverse (x : WittVec m g) :
    readFrame m g (frameMap m g x) = x := by
  apply Prod.ext
  · funext i
    simp only [readFrame, frameMap, frame_left, frame_right, frame_first]
  · apply Prod.ext
    · funext i
      cases i with
      | inl j =>
        exact frame_left_rest (m := m) (g := g)
          (fun i => framePlus (x.1 i) (x.2.2 i))
          (fun i => frameMinus (x.1 i) (x.2.2 i)) x.2.1 j
      | inr j =>
        exact frame_right_rest (m := m) (g := g)
          (fun i => framePlus (x.1 i) (x.2.2 i))
          (fun i => frameMinus (x.1 i) (x.2.2 i)) x.2.1 j
    · funext i
      simp only [readFrame, frameMap, frame_left, frame_right, frame_last]

end BMSZ.TypeA.Induction.Hermitian
