import CombUnipotent.Unitary.WittForm
import CombUnipotent.Unitary.WittBlockMove

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- Testing two matrices is testing their adjoint product. -/
theorem witt_compose (A C : Outer m) (x y : OuterVec m) : dualValue (A *ᵥ x) (C *ᵥ y) = dualValue x ((Aᴴ * C) *ᵥ y) := by
  rw [witt_move A x (C *ᵥ y), Matrix.mulVec_mulVec]

end BMSZ.TypeA.Induction.Hermitian
