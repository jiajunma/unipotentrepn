import CombUnipotent.Unitary.WittForm
import CombUnipotent.Unitary.WittBlockTests
import CombUnipotent.Unitary.WittBlockUnique

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The full Witt form removes every free choice in the last block. -/
theorem witt_form (h : (Outer m)ˣ) (B : Sq g) (C : Outer m) :
    Preserves g h.val B C ↔ Unitary g B ∧ C = (h⁻¹).valᴴ := by rw [witt_tests, witt_unique h C]

end BMSZ.TypeA.Induction.Hermitian
