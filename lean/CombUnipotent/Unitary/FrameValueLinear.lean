import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CombUnipotent.Unitary.WittFrame
import CombUnipotent.Unitary.FrameValueInverse
import CombUnipotent.Unitary.FrameValueReconstruct
import CombUnipotent.Unitary.FrameValueAdd
import CombUnipotent.Unitary.FrameValueScale

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Covariant Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The frame defines a complex linear equivalence with the given inverse. -/
theorem frame_linear (m : ℕ) (g : GroupLabel) :
    ∃ e : WittVec m g ≃ₗ[ℂ] V (enlarged m g), (∀ x, e x = frameMap m g x) ∧ ∀ y, e.symm y = readFrame m g y := by
  refine ⟨{ toFun := frameMap m g
            invFun := readFrame m g
            left_inv := frame_inverse
            right_inv := frame_reconstruct
            map_add' := frame_add
            map_smul' := frame_scale }, ?_, ?_⟩
  · intro x
    rfl
  · intro y
    rfl

end BMSZ.TypeA.Induction.Hermitian
