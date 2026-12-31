import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CombUnipotent.Unitary.WittFrame
import CombUnipotent.Unitary.FrameValueRead
import CombUnipotent.Unitary.FrameValueIsometry
import CombUnipotent.Unitary.FrameValueInverse

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Covariant Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- Isometry of the conjugated action is exactly the three block test. -/
theorem frame_test (A : Outer m) (B : Sq g) (C : Outer m) :
    (∀ x y : V (enlarged m g), Q (enlarged m g) (frameMap m g (wittAction g A B C (readFrame m g x))) (frameMap m g (wittAction g A B C (readFrame m g y))) = Q (enlarged m g) x y) ↔ Preserves g A B C := by
  constructor
  · intro h x y
    have h' := h (frameMap m g x) (frameMap m g y)
    simpa only [frame_inverse, frame_isometry] using h'
  · intro h x y
    rw [frame_isometry]
    exact (h (readFrame m g x) (readFrame m g y)).trans (frame_read x y)

end BMSZ.TypeA.Induction.Hermitian
