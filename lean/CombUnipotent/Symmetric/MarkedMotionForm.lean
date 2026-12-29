import CombUnipotent.Symmetric.MarkedConjugation
import CombUnipotent.Symmetric.MarkedVelocity
import Mathlib.Algebra.Lie.OfAssociative

/-! # The conjugation on the complex diagonal coordinates of a Cartan torus -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open scoped ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (x : Marked n) (u : Bool)

/-- The infinitesimal involution conjugates the partner coordinate.
For a unitary torus it also changes sign. -/
def motionOp : (Fin n → ℂ) →ₗ⋆[ℂ] (Fin n → ℂ) where
  toFun z i := if u then -conj (z (x.partner i)) else conj (z (x.partner i))
  map_add' z w := by
    funext i
    cases u <;> simp [add_comm]
  map_smul' c z := by
    funext i
    cases u <;> simp

def motionForm : Conjugation (Fin n → ℂ) where
  op := motionOp x u
  sq := by
    intro z
    funext i
    cases u <;> simp [motionOp, x.twice i]
  bracket := by
    intro z w
    simp only [Ring.lie_def, mul_comm z w, mul_comm (motionOp x u z) (motionOp x u w),
      sub_self, map_zero]

end BMSZ.Counting.Symmetric.Marked.Cartan
