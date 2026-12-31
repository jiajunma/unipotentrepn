import CombUnipotent.Unitary.WittForm

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The inverse adjoint has the required product. -/
theorem witt_dual (h : (Outer m)ˣ) : h.valᴴ * (h⁻¹).valᴴ = 1 := by
  rw [← Matrix.conjTranspose_mul]
  have hinv : (h⁻¹).val * h.val = 1 := Units.inv_mul h
  rw [hinv, Matrix.conjTranspose_one]

end BMSZ.TypeA.Induction.Hermitian
