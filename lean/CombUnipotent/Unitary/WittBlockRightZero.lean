import CombUnipotent.Unitary.WittForm

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- Zero in the paired coordinate contributes nothing. -/
theorem witt_right_zero (x : OuterVec m) : dualValue x 0 = 0 := by
  rw [dualValue, star_zero, zero_dotProduct]

end BMSZ.TypeA.Induction.Hermitian
