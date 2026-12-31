import CombUnipotent.Unitary.WittForm

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- Zero in the first extreme coordinate contributes nothing. -/
theorem witt_left_zero (x : OuterVec m) : dualValue 0 x = 0 := by simp [dualValue]

end BMSZ.TypeA.Induction.Hermitian
