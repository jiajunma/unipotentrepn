import CombUnipotent.Unitary.WittForm
import CombUnipotent.Unitary.WittBlockLeftZero

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- Ambient isometry forces the residual group equation. -/
theorem witt_middle (hp : Preserves g A B C) : Unitary g B := by
  intro v w
  have h := hp (0, v, 0) (0, w, 0)
  simpa [wittValue, wittAction, Matrix.mulVec_zero, witt_left_zero] using h

end BMSZ.TypeA.Induction.Hermitian
