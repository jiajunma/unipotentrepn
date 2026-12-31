import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CombUnipotent.Unitary.WittFrame
import CombUnipotent.Unitary.FrameValueInverse
import CombUnipotent.Unitary.FrameValueReconstruct

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Covariant Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The frame is bijective in every signature. -/
theorem frame_bijective (m : ℕ) (g : GroupLabel) : Function.Bijective (frameMap m g) := by
  have hleft : Function.LeftInverse (readFrame m g) (frameMap m g) := by
    intro x
    exact frame_inverse x
  have hright : Function.RightInverse (readFrame m g) (frameMap m g) := by
    intro y
    exact frame_reconstruct y
  exact ⟨hleft.injective, hright.surjective⟩

end BMSZ.TypeA.Induction.Hermitian
