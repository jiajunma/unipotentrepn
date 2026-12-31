import CombUnipotent.Unitary.WittForm
import CombUnipotent.Unitary.WittBlockMiddle
import CombUnipotent.Unitary.WittBlockProduct
import CombUnipotent.Unitary.WittBlockExtreme
import CombUnipotent.Unitary.WittBlockSufficient

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The full isometry test in three blocks. -/
theorem witt_tests (A : Outer m) (B : Sq g) (C : Outer m) :
    Preserves g A B C ↔ Unitary g B ∧ Aᴴ * C = 1 := by
  constructor
  · intro hp
    exact ⟨witt_middle hp, witt_product (witt_extreme hp)⟩
  · rintro ⟨hB, hC⟩
    exact witt_sufficient hB hC

end BMSZ.TypeA.Induction.Hermitian
