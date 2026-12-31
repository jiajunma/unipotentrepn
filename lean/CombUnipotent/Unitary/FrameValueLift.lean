import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CombUnipotent.Unitary.WittFrame
import CombUnipotent.Unitary.FrameValueTest
import CombUnipotent.Unitary.WittBlockImage

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Covariant Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The orthogonal block action on the enlarged signature preserves the full form. -/
theorem frame_lift (h : (Outer m)ˣ) (y : group g) :
    ∀ x w : V (enlarged m g), Q (enlarged m g) (frameMap m g (wittAction g h.val y.val.1.val (h⁻¹).valᴴ (readFrame m g x))) (frameMap m g (wittAction g h.val y.val.1.val (h⁻¹).valᴴ (readFrame m g w))) = Q (enlarged m g) x w := by
  exact (frame_test h.val y.val.1.val (h⁻¹).valᴴ).mpr (witt_image h y).1

end BMSZ.TypeA.Induction.Hermitian
