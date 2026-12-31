import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CombUnipotent.Unitary.WittFrame
import CombUnipotent.Unitary.FrameValueTest
import CombUnipotent.Unitary.WittBlockForm

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Covariant Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The signature model forces the inverse adjoint on the last block. -/
theorem frame_unique (h : (Outer m)ˣ) (B : Sq g) (C : Outer m) :
    (∀ x y : V (enlarged m g), Q (enlarged m g) (frameMap m g (wittAction g h.val B C (readFrame m g x))) (frameMap m g (wittAction g h.val B C (readFrame m g y))) = Q (enlarged m g) x y) ↔ Unitary g B ∧ C = (h⁻¹).valᴴ := by
  rw [frame_test h.val B C, witt_form h B C]

end BMSZ.TypeA.Induction.Hermitian
