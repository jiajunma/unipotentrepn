import CombUnipotent.Unitary.WittForm

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The adjoint moves the first matrix to the second variable. -/
theorem witt_move (A : Outer m) (x y : OuterVec m) :
    dualValue (A *ᵥ x) y = dualValue x (Aᴴ *ᵥ y) := by
  unfold dualValue
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  exact Matrix.dotProduct_mulVec (star y) A x

end BMSZ.TypeA.Induction.Hermitian
