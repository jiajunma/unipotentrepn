import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CombUnipotent.Unitary.WittFrame
import CombUnipotent.Unitary.FrameValueReconstruct
import CombUnipotent.Unitary.FrameValueIsometry

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Covariant Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The inverse frame is an isometry as well. -/
theorem frame_read (x y : V (enlarged m g)) :
    wittValue g (readFrame m g x) (readFrame m g y) = Q (enlarged m g) x y := by
  rw [← frame_isometry, frame_reconstruct, frame_reconstruct]

end BMSZ.TypeA.Induction.Hermitian
