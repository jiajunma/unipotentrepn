import CombUnipotent.Unitary.WittForm

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- Ordinary block isometries have no central ambiguity. -/
theorem witt_ordinary (hg : g.1 = false) (A : Outer m) (B : Sq g) (C : Outer m) (z : ℂˣ) :
    BlockPoint g A B C z ↔ Preserves g A B C ∧ z.val = 1 := by
  simp [BlockPoint, hg]

end BMSZ.TypeA.Induction.Hermitian
