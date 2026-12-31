import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CombUnipotent.Unitary.WittFrame
import CombUnipotent.Unitary.FrameValueLeft
import CombUnipotent.Unitary.FrameValueRight
import CombUnipotent.Unitary.FrameValueLeftRest
import CombUnipotent.Unitary.FrameValueRightRest
import CombUnipotent.Unitary.FrameValuePositive
import CombUnipotent.Unitary.FrameValueNegative

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Covariant Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- Every vector in the enlarged signature is represented. -/
theorem frame_reconstruct (y : V (enlarged m g)) :
    frameMap m g (readFrame m g y) = y := by
  funext i
  cases i with
  | inl i =>
    refine Fin.addCases (m := m) (n := g.2.1) (fun i => ?_) (fun j => ?_) i
    · rw [frameMap, frame_left] <;> exact frame_positive _ _
    · rw [frameMap, frame_left_rest] <;> rfl
  | inr i =>
    refine Fin.addCases (m := m) (n := g.2.2) (fun i => ?_) (fun j => ?_) i
    · rw [frameMap, frame_right] <;> exact frame_negative _ _
    · rw [frameMap, frame_right_rest] <;> rfl

end BMSZ.TypeA.Induction.Hermitian
