import CombUnipotent.Unitary.WittForm

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- Taking adjoints reverses the pairing equation. -/
theorem witt_reciprocal (h : Aᴴ * C = 1) : Cᴴ * A = 1 := by
  have h' := congrArg Matrix.conjTranspose h
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] using h'

end BMSZ.TypeA.Induction.Hermitian
